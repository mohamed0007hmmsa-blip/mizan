//! Engineered-rules uniqueness: GENERATE -> CHECK -> ADD RULE.
//! Faithful port of `engine/uniqueness.py` (1985 lines); the
//! ruler must not change, so every decision here is a function
//! of the inputs and the NODE budgets alone, exactly as in
//! Python (Round 6 determinism: the `time_budget_s` /
//! `loop_time_budget_s` parameters are accepted for call
//! compatibility but NEVER cut a search or end the loop; the
//! `seconds` fields still measure elapsed wall time, as
//! reporting only).
//!
//! How the check works ([`count_solutions`]): exhaustive
//! backtracking over the cell space, with pruning, capped at
//! `cap` solutions. Symmetry rules collapse cells into mirror
//! classes; tiling is enforced by pruning. The per-cell domain
//! is the reduced domain (mentioned colours/symbols plus one
//! representative unmentioned value each), and the freedom
//! analysis (`freedom_witness`) catches the collapse case
//! where two real drawings differ only in unmentioned
//! attributes. The leaf check is the ONE rule checker
//! ([`engine_rules::rules::check_rule`]).
//!
//! Unconstrained mode ([`enforce_uniqueness_expanded`]): the
//! prompt says any symbol may be used and the scorer accepts any
//! symbol, so uniqueness over the finite palette alone would be a
//! false claim (adversarial witness, 2026-12-18: swapping the
//! ideal's `D` for a novel `§` satisfied every rule). The
//! expanded check therefore runs over the palette plus every
//! symbol the rules mention plus ONE fresh symbol mentioned by
//! no rule. That one representative decides the whole infinite
//! domain: mapping every symbol outside the expanded alphabet
//! to the fresh representative preserves satisfaction of every
//! rule kind (mentioned values are fixed, filled/empty and
//! block equality are preserved), so a second solution over all
//! symbols would map to a second solution in the expanded
//! domain -- and the ideal, which never uses the representative,
//! would have to equal it, contradiction. Discriminators added
//! by the expanded loop are forbidden from mentioning the
//! representative; otherwise it would stop being fresh and the
//! next novel symbol could slip through.
//!
//! How the loop works ([`enforce_uniqueness`]): count; if a
//! second solution exists, add a discriminating rule that holds
//! on the ideal and fails on the other solution (ranked:
//! structural, equal division, counts/percentages/mixed,
//! adjacency, exclusion, per-cell `position` LAST), chosen by
//! a density probe; repeat until unique or the addition budget
//! is spent. A non-unique task is never issued as unique.
//!
//! Python exceptions become `Err(String)` with the same
//! message where Python raises (`check_uniqueness` on an ideal
//! violating its own rules; the internal AssertionErrors for a
//! broken counter / freedom witness). Inside
//! [`count_solutions`] an unknown rule kind (or an over-bound
//! pyramid) is the degenerate unproven outcome, never a panic
//! and never a silently skipped constraint.

use crate::propagate::prove_unique;
use engine_core::blocks::{Block, Drawing};
use engine_core::program::{Rule, Task};
use engine_core::rule_int_param as int_param;
use engine_rules::rules::{
    percent_to_count, rule_identity, try_check_rule, try_pyramid_cells, validate_rule_params,
};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

/// Minimum task strength: at least this many rules.
pub const MIN_RULES: usize = 2;
/// Minimum task strength: at least this many filled cells.
pub const MIN_FILLED_CELLS: usize = 3;

/// How many discriminating rules the loop may add before
/// giving up and labelling the task non-unique.
pub const MAX_DISCRIMINATORS: usize = 20;

/// Default node budget for one uniqueness count. Only the NODE
/// budget binds (Round 6 determinism).
pub const DEFAULT_NODE_BUDGET: u64 = 100000;
/// Default value of the accepted-but-ignored `time_budget_s`
/// parameter (call compatibility); never cuts a search.
pub const DEFAULT_TIME_BUDGET_S: f64 = 10.0;

/// Largest grid [`count_solutions`] will set up a search for
/// (256x256; issued tasks are at most 7x7 and the largest
/// complexity grids 41x41). The node budget bounds only the
/// search, NOT the setup: symmetry classes, per-class domains
/// and six neighbour lists per cell are materialised before
/// the first node, so a 1024x1024 grid cost ~26s of setup at
/// node_budget=1 and the previous 16_777_216-cell admission
/// extrapolated past 400s / multiple GiB (2026-12-24 audit).
/// Above this bound the count is refused typed
/// (`refusal = Some(..)`, count 0, `exhausted = false`):
/// unproven, never a verdict, decided before any setup.
pub const MAX_COUNT_CELLS: usize = 65_536;
/// Largest alphabet pair count (`alphabet.len() *
/// colors.len()`) [`count_solutions`] accepts (issued tasks
/// use at most 8x8=64; the house gate pair bound). Setup
/// dedup/mention scans are quadratic in palette size: a
/// 50_000-symbol alphabet on a 2x2 grid cost ~11.6s before
/// the first node (2026-12-24 audit).
pub const MAX_COUNT_ALPHABET_PAIRS: usize = 4096;
/// Largest rule count [`count_solutions`] accepts; setup and
/// every search node scan the rule list, so an unbounded
/// forged rule list is time amplification the node budget
/// does not price. Issued tasks carry dozens of rules.
pub const MAX_COUNT_RULES: usize = 4096;
/// Largest total rule-parameter bytes [`count_solutions`]
/// accepts; one `equal_division` values list with a million
/// entries makes the mentioned-value scan quadratic before
/// the first node. Legitimate lists name palette values.
pub const MAX_COUNT_RULE_PARAM_BYTES: usize = 262_144;
/// Largest stored-solution cell count
/// (`min(cap, node_budget + 1) * cells`) [`count_solutions`]
/// accepts: every stored solution is a full drawing, and at
/// most one solution is found per search node, so this
/// bounds solution memory without refusing the internal
/// density probe (cap 1e9, node budget 800, small grids).
pub const MAX_COUNT_SOLUTION_CELLS: u128 = 16_777_216;

/// Density-probe budgets for ranking discriminator candidates
/// (see the Python module comment): cap effectively infinite,
/// node budget binds.
const SCORE_CAP: usize = 1_000_000_000;
const SCORE_NODE_BUDGET: u64 = 800;

/// Uniqueness methods that count as a PROOF for the confirmed
/// policy: exhaustive enumeration, deterministic forced
/// propagation, or forced propagation over the private
/// constraints that pin a semantic/compositional/custom ideal.
/// This is the one method set every admission gate uses; the
/// battery gate previously recognised the private-constraints
/// method while `is_confirmed` did not, so the same task could
/// be confirmed at one gate and unconfirmed at another.
/// "unproven" / "not-unique" / "not-checked" / construction-only
/// labels never confirm a task. A recognised label is still
/// only a claim: [`verify_task_certificate`] re-runs the proof
/// on the task's own rules and ideal before admission.
pub const CONFIRMED_UNIQUENESS_METHODS: [&str; 3] = [
    "exhaustive",
    "propagation",
    "propagation(private-constraints)",
];

/// Fresh-symbol representatives for the expanded (unconstrained)
/// uniqueness domain, in preference order. The first candidate
/// that is neither in the palette nor mentioned by any rule is
/// the representative; it is never issued in a prompt or an
/// ideal, it only stands for "some symbol outside the palette".
pub const NOVEL_SYMBOL_CANDIDATES: [&str; 8] = [
    "\u{00a7}", "\u{00b6}", "\u{2020}", "\u{2021}", "\u{03a9}", "\u{03bb}", "\u{03c0}", "\u{221e}",
];

/// Whether `rule` mentions `symbol` as a symbol value (count /
/// percentage / mixed / equal-division values, adjacency sides,
/// position symbol). Colour values with the same spelling do
/// not count.
pub fn rule_mentions_symbol(rule: &Rule, symbol: &str) -> bool {
    match rule.kind.as_str() {
        "count" | "percentage" => rule.get("target") == "symbol" && rule.get("value") == symbol,
        "mixed" => {
            rule.get("target") == "symbol"
                && (rule.get("value1") == symbol || rule.get("value2") == symbol)
        }
        "equal_division" => {
            rule.get("target") == "symbol" && rule.get("values").split(',').any(|v| v == symbol)
        }
        "adjacency_ban" | "adjacency_require" => {
            [rule.get("first"), rule.get("second")].iter().any(|side| {
                let (skind, value) = partition_side(side);
                skind == "symbol" && value == symbol
            })
        }
        "position" => rule.get("symbol") == symbol,
        _ => false,
    }
}

/// The fresh representative symbol for `alphabet` + `rules`:
/// first candidate outside the palette and mentioned by no rule.
/// Panics only if every candidate is taken (a palette/rule set
/// using all eight; generation palettes never do).
pub fn fresh_novel_symbol(alphabet: &[String], rules: &[Rule]) -> String {
    // First the documented candidates (valid tasks unchanged);
    // if a corrupt palette mentions all eight, lengthen the
    // representative instead of panicking -- a fresh symbol
    // always exists.
    for reps in 1..=64usize {
        for cand in NOVEL_SYMBOL_CANDIDATES {
            let symbol = cand.repeat(reps);
            if !alphabet.contains(&symbol)
                && !rules.iter().any(|r| rule_mentions_symbol(r, &symbol))
            {
                return symbol;
            }
        }
    }
    // Unreachable in practice (512 distinct candidates); still
    // never panic on the certificate path.
    let mut symbol = NOVEL_SYMBOL_CANDIDATES[0].repeat(65);
    while alphabet.contains(&symbol) || rules.iter().any(|r| rule_mentions_symbol(r, &symbol)) {
        symbol.push_str(NOVEL_SYMBOL_CANDIDATES[0]);
    }
    symbol
}

/// Deduplicate an alphabet preserving order (alphabets are sets;
/// duplicates must not create phantom freedom or panic the
/// freedom witness).
fn dedup(values: &[String]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for v in values {
        if !out.contains(v) {
            out.push(v.clone());
        }
    }
    out
}

/// The expanded uniqueness alphabet: palette, plus every symbol
/// the rules mention (so an imported rule about an off-palette
/// symbol is decided, not assumed away), plus one fresh
/// representative for every other writable symbol. See the
/// module docs for why one representative decides the infinite
/// domain.
pub fn expanded_alphabet(alphabet: &[String], rules: &[Rule]) -> Vec<String> {
    let mut out: Vec<String> = dedup(alphabet);
    for rule in rules {
        let mentioned: Vec<String> = match rule.kind.as_str() {
            "count" | "percentage" if rule.get("target") == "symbol" => {
                vec![rule.get("value").to_string()]
            }
            "mixed" if rule.get("target") == "symbol" => {
                vec![
                    rule.get("value1").to_string(),
                    rule.get("value2").to_string(),
                ]
            }
            "equal_division" if rule.get("target") == "symbol" => rule
                .get("values")
                .split(',')
                .map(|v| v.to_string())
                .collect(),
            "adjacency_ban" | "adjacency_require" => [rule.get("first"), rule.get("second")]
                .iter()
                .filter_map(|side| {
                    let (skind, value) = partition_side(side);
                    if skind == "symbol" {
                        Some(value.to_string())
                    } else {
                        None
                    }
                })
                .collect(),
            "position" => vec![rule.get("symbol").to_string()],
            _ => Vec::new(),
        };
        for value in mentioned {
            if !out.contains(&value) {
                out.push(value);
            }
        }
    }
    out.push(fresh_novel_symbol(alphabet, rules));
    out
}

/// Python `side.partition(":")`: (before, after); no colon
/// gives (side, "").
fn partition_side(side: &str) -> (&str, &str) {
    match side.split_once(':') {
        Some((k, v)) => (k, v),
        None => (side, ""),
    }
}

/// Python `_rect_cells`: row-major rectangle cells, clamped
/// to the grid (as in engine-rules). Both callers discard
/// out-of-grid cells, so clamping changes no result; without
/// it a forged exclusion rectangle (x1=y1=100000) tried to
/// materialise 10^10 cells and OOM-killed the process
/// instead of returning the degenerate/count outcome.
fn rect_cells(rect: (i64, i64, i64, i64), width: i64, height: i64) -> Vec<(i64, i64)> {
    let (x0, y0, x1, y1) = rect;
    let mut out = Vec::new();
    for y in y0.max(0)..=y1.min(height - 1) {
        for x in x0.max(0)..=x1.min(width - 1) {
            out.push((x, y));
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Reports
// ---------------------------------------------------------------------------

/// Result of [`count_solutions`]. `count` is capped at `cap`
/// (2 by default): a count of 2 means "at least 2".
/// `solutions` holds up to `cap` distinct satisfying drawings.
/// `exhausted` is true only when the whole search space was
/// visited within budget -- a count from an unexhausted search
/// is a lower bound, never a verdict.
#[derive(Clone, Debug)]
pub struct CountOutcome {
    /// Count.
    pub count: usize,
    /// Solutions found.
    pub solutions: Vec<Drawing>,
    /// Search nodes visited.
    pub nodes: u64,
    /// Elapsed wall-clock seconds (reporting only; never cuts a search).
    pub seconds: f64,
    /// Whether the budget was exhausted.
    pub exhausted: bool,
    /// Typed refusal reason when the input was rejected
    /// before searching (degenerate or above a declared
    /// `MAX_COUNT_*` bound): count is 0 and `exhausted` is
    /// false, so a refusal can never read as a verdict.
    /// `None` when the search actually ran (including a
    /// budget- or cap-stopped search).
    pub refusal: Option<String>,
}

/// Result of [`check_uniqueness`] / [`enforce_uniqueness`].
/// `unique` is true only when the check proved exactly one
/// satisfying drawing. `method` names how that was decided:
/// "exhaustive", "propagation", "unproven", or "not-unique".
#[derive(Clone, Debug)]
pub struct UniquenessReport {
    /// Whether uniqueness was proven for this task.
    pub unique: bool,
    /// Method tag.
    pub method: String,
    /// Detail record.
    pub detail: String,
    /// Second solution, when found.
    pub second_solution: Option<Drawing>,
    /// Number added.
    pub n_added: usize,
    /// Search nodes visited.
    pub nodes: u64,
    /// Elapsed wall-clock seconds (reporting only; never cuts a search).
    pub seconds: f64,
    /// Position-rule fraction.
    pub position_rule_fraction: f64,
    /// Whether uniqueness holds only via global rules.
    pub global_only_unique: bool,
}

impl UniquenessReport {
    fn new(unique: bool, method: &str, detail: String) -> UniquenessReport {
        UniquenessReport {
            unique,
            method: method.to_string(),
            detail,
            second_solution: None,
            n_added: 0,
            nodes: 0,
            seconds: 0.0,
            position_rule_fraction: 0.0,
            global_only_unique: false,
        }
    }
}

// ---------------------------------------------------------------------------
// Mentioned values and the reduced domain
// ---------------------------------------------------------------------------

/// Colours and symbols any rule mentions (sorted, deduplicated
/// -- Python keeps sets and only ever tests membership or
/// sorts them), plus one representative unmentioned colour /
/// symbol (or None when every value is mentioned).
fn mentioned_values(
    rules: &[Rule],
    alphabet: &[String],
    colors: &[String],
) -> (Vec<String>, Vec<String>, Option<String>, Option<String>) {
    let mut mentioned_colors: Vec<String> = Vec::new();
    let mut mentioned_symbols: Vec<String> = Vec::new();
    let add_color = |v: &str, mc: &mut Vec<String>| {
        if !mc.iter().any(|c| c == v) {
            mc.push(v.to_string());
        }
    };
    for rule in rules {
        match rule.kind.as_str() {
            "count" | "percentage" => {
                if rule.get("target") == "color" {
                    add_color(rule.get("value"), &mut mentioned_colors);
                } else {
                    add_color(rule.get("value"), &mut mentioned_symbols);
                }
            }
            "mixed" => {
                let target = rule.get("target");
                for value in [rule.get("value1"), rule.get("value2")] {
                    if target == "color" {
                        add_color(value, &mut mentioned_colors);
                    } else {
                        add_color(value, &mut mentioned_symbols);
                    }
                }
            }
            "equal_division" => {
                let target = rule.get("target");
                for value in rule.get("values").split(',') {
                    if target == "color" {
                        add_color(value, &mut mentioned_colors);
                    } else {
                        add_color(value, &mut mentioned_symbols);
                    }
                }
            }
            "adjacency_ban" | "adjacency_require" => {
                for side in [rule.get("first"), rule.get("second")] {
                    let (skind, value) = partition_side(side);
                    if skind == "color" {
                        add_color(value, &mut mentioned_colors);
                    } else {
                        add_color(value, &mut mentioned_symbols);
                    }
                }
            }
            "position" => {
                add_color(rule.get("color"), &mut mentioned_colors);
                add_color(rule.get("symbol"), &mut mentioned_symbols);
            }
            _ => {}
        }
    }
    mentioned_colors.sort();
    mentioned_symbols.sort();
    let other_color = colors
        .iter()
        .find(|c| !mentioned_colors.contains(c))
        .cloned();
    let other_symbol = alphabet
        .iter()
        .find(|s| !mentioned_symbols.contains(s))
        .cloned();
    (
        mentioned_colors,
        mentioned_symbols,
        other_color,
        other_symbol,
    )
}

/// The reduced pair domain: the cross product of {mentioned
/// colours, one unmentioned representative} x {mentioned
/// symbols, one unmentioned representative}, sorted.
fn domain_pairs(
    rules: &[Rule],
    alphabet: &[String],
    colors: &[String],
) -> (Vec<(String, String)>, Option<String>, Option<String>) {
    let (mc, ms, other_c, other_s) = mentioned_values(rules, alphabet, colors);
    // Adversarial fuzz (independent.rs): a mentioned value outside
    // the passed alphabets is NOT a domain value. Including it let
    // the counter "solve" e.g. mixed n1=2 of a symbol outside the
    // alphabet with drawings the domain forbids (brute=0,
    // engine=1). Valid generated tasks mention only palette
    // values, so issued-task behaviour is unchanged.
    let mut color_choices: Vec<String> = mc.into_iter().filter(|c| colors.contains(c)).collect();
    let ms: Vec<String> = ms.into_iter().filter(|s| alphabet.contains(s)).collect();
    if let Some(c) = &other_c {
        if !color_choices.contains(c) {
            color_choices.push(c.clone());
        }
    }
    color_choices.sort();
    let mut symbol_choices = ms;
    if let Some(s) = &other_s {
        if !symbol_choices.contains(s) {
            symbol_choices.push(s.clone());
        }
    }
    symbol_choices.sort();
    let pairs = color_choices
        .iter()
        .flat_map(|c| symbol_choices.iter().map(move |s| (c.clone(), s.clone())))
        .collect();
    (pairs, other_c, other_s)
}

// ---------------------------------------------------------------------------
// Symmetry classes
// ---------------------------------------------------------------------------

struct UnionFind {
    parent: BTreeMap<(i64, i64), (i64, i64)>,
}

impl UnionFind {
    fn new(items: &[(i64, i64)]) -> UnionFind {
        UnionFind {
            parent: items.iter().map(|&i| (i, i)).collect(),
        }
    }
    fn find(&mut self, item: (i64, i64)) -> (i64, i64) {
        let mut item = item;
        while self.parent[&item] != item {
            let grand = self.parent[&self.parent[&item]];
            self.parent.insert(item, grand);
            item = self.parent[&item];
        }
        item
    }
    fn union(&mut self, a: (i64, i64), b: (i64, i64)) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            self.parent.insert(rb, ra);
        }
    }
}

/// Mirror orbits: cells linked by a symmetry rule must hold
/// the same block (and emptiness mirrors too). Returns the
/// classes in deterministic order (Python
/// `_symmetry_classes`).
pub fn symmetry_classes(rules: &[Rule], width: usize, height: usize) -> Vec<Vec<(i64, i64)>> {
    let (w, h) = (width as i64, height as i64);
    let cells: Vec<(i64, i64)> = (0..h).flat_map(|y| (0..w).map(move |x| (x, y))).collect();
    let mut uf = UnionFind::new(&cells);
    for rule in rules {
        if rule.kind != "symmetry" {
            continue;
        }
        let axis = rule.get("axis");
        // Unknown axis: no collapse (was silently horizontal);
        // count_solutions rejects such rules outright.
        let axes: Vec<&str> = match axis {
            "both" => vec!["vertical", "horizontal"],
            "vertical" | "horizontal" => vec![axis],
            _ => Vec::new(),
        };
        for &(x, y) in &cells {
            for ax in &axes {
                if *ax == "vertical" {
                    uf.union((x, y), (w - 1 - x, y));
                } else {
                    uf.union((x, y), (x, h - 1 - y));
                }
            }
        }
    }
    let mut groups: BTreeMap<(i64, i64), Vec<(i64, i64)>> = BTreeMap::new();
    for &cell in &cells {
        let root = uf.find(cell);
        groups.entry(root).or_default().push(cell);
    }
    let mut classes: Vec<Vec<(i64, i64)>> = groups
        .into_values()
        .map(|mut g| {
            g.sort();
            g
        })
        .collect();
    classes.sort_by(|a, b| (a.len(), a[0]).cmp(&(b.len(), b[0])));
    classes
}

// ---------------------------------------------------------------------------
// The counter
// ---------------------------------------------------------------------------

/// Compiled rule for the hot path (Python's plain tuples):
/// integer indices only, no `Rule.get` per node.
enum Compiled {
    Count {
        pidx: usize,
        n: i64,
        op: String,
    },
    Percentage {
        pidx: usize,
        p: i64,
        op: String,
    },
    Mixed {
        pidx1: usize,
        n1: i64,
        pidx2: usize,
        p2: i64,
        // value1 == value2: the "remaining" cells hold none of
        // value2 by definition; observed2 pruning would be unsound
        // (adversarial fuzz, independent.rs).
        same_value: bool,
    },
    EqualDivision {
        pidxs: Vec<usize>,
        each: i64,
    },
    Adjacency {
        ban: bool,
        first_is_color: bool,
        first_val: String,
        second_is_color: bool,
        second_val: String,
        direction: String,
        radius: i64,
    },
    Position {
        cell_idx: usize,
        value_id: i64,
    },
    Exclusion {
        cells: Vec<usize>,
    },
    Construction {
        cells: Vec<usize>,
    },
    Symmetry,
    Tiling,
}

const MISSING: i64 = -2; // unassigned cell (distinct from -1 = empty)

struct Counter {
    rules: Vec<Rule>,
    width: usize,
    cap: usize,
    node_budget: u64,
    order: Vec<usize>,
    class_domain_ids: Vec<Vec<i64>>,
    class_cells_idx: Vec<Vec<usize>>,
    class_check_idx: Vec<Vec<usize>>,
    /// Sorted changed-cell indices per class (Python's set;
    /// membership only).
    class_changed_idx: Vec<Vec<usize>>,
    class_possible_idx: Vec<Vec<usize>>,
    /// Whether the class domain contains any filled value.
    /// `fillable` must count these, not only classes that can
    /// hold a tracked pair: when every tracked value is outside
    /// the domain, the old count was 0 and percentage/mixed/
    /// equal-division pruning killed valid branches (fuzz-found:
    /// percentage of an out-of-palette colour claimed unique).
    class_can_fill: Vec<bool>,
    neigh_by_dr: BTreeMap<(String, i64), Vec<Vec<usize>>>,
    tile_idx: Vec<Vec<usize>>,
    compiled: Vec<Compiled>,
    val_color: Vec<String>,
    val_symbol: Vec<String>,
    val_color_pair: Vec<i64>,
    val_symbol_pair: Vec<i64>,
    obs: Vec<i64>,
    can_hold: Vec<i64>,
    fillable: i64,
    filled_now: i64,
    assignment: Vec<i64>,
    solutions: Vec<Drawing>,
    nodes: u64,
    budget_hit: bool,
}

impl Counter {
    fn assign_class(&mut self, ci: usize, val: i64) {
        let size = self.class_cells_idx[ci].len() as i64;
        for k in 0..self.class_cells_idx[ci].len() {
            let idx = self.class_cells_idx[ci][k];
            self.assignment[idx] = val;
        }
        for k in 0..self.class_possible_idx[ci].len() {
            let pidx = self.class_possible_idx[ci][k];
            self.can_hold[pidx] -= size;
        }
        if self.class_can_fill[ci] {
            self.fillable -= size;
        }
        if val >= 0 {
            self.filled_now += size;
            let pc = self.val_color_pair[val as usize];
            if pc >= 0 {
                self.obs[pc as usize] += size;
            }
            let ps = self.val_symbol_pair[val as usize];
            if ps >= 0 {
                self.obs[ps as usize] += size;
            }
        }
    }

    fn unassign_class(&mut self, ci: usize, val: i64) {
        let size = self.class_cells_idx[ci].len() as i64;
        for k in 0..self.class_cells_idx[ci].len() {
            let idx = self.class_cells_idx[ci][k];
            self.assignment[idx] = MISSING;
        }
        for k in 0..self.class_possible_idx[ci].len() {
            let pidx = self.class_possible_idx[ci][k];
            self.can_hold[pidx] += size;
        }
        if self.class_can_fill[ci] {
            self.fillable += size;
        }
        if val >= 0 {
            self.filled_now -= size;
            let pc = self.val_color_pair[val as usize];
            if pc >= 0 {
                self.obs[pc as usize] -= size;
            }
            let ps = self.val_symbol_pair[val as usize];
            if ps >= 0 {
                self.obs[ps as usize] -= size;
            }
        }
    }

    /// Monotone-safe pruning on the current partial assignment
    /// (Python `_partial_ok`, branch for branch). Returns false
    /// only when no completion can satisfy every rule.
    fn partial_ok(&self, ci: usize) -> bool {
        let filled = self.filled_now;
        let to_check = &self.class_check_idx[ci];
        let changed = &self.class_changed_idx[ci];
        let in_changed = |idx: usize| changed.binary_search(&idx).is_ok();

        for entry in &self.compiled {
            match entry {
                Compiled::Position { cell_idx, value_id } => {
                    if in_changed(*cell_idx) && self.assignment[*cell_idx] != *value_id {
                        return false;
                    }
                }
                Compiled::Exclusion { cells } => {
                    for &idx in cells {
                        if in_changed(idx) && self.assignment[idx] >= 0 {
                            return false;
                        }
                    }
                }
                Compiled::Count { pidx, n, op } => {
                    let observed = self.obs[*pidx];
                    match op.as_str() {
                        "==" => {
                            if observed > *n || observed + self.can_hold[*pidx] < *n {
                                return false;
                            }
                        }
                        "<=" => {
                            if observed > *n {
                                return false;
                            }
                        }
                        ">=" if observed + self.can_hold[*pidx] < *n => {
                            return false;
                        }
                        _ => {}
                    }
                }
                Compiled::EqualDivision { pidxs, each } => {
                    let total = pidxs.len() as i64 * each;
                    if filled > total {
                        return false;
                    }
                    if filled + self.fillable < total {
                        return false;
                    }
                    for &pidx in pidxs {
                        let observed = self.obs[pidx];
                        if observed > *each || observed + self.can_hold[pidx] < *each {
                            return false;
                        }
                    }
                }
                Compiled::Percentage { pidx, p, op } => {
                    let observed = self.obs[*pidx];
                    let max_v = self.can_hold[*pidx];
                    let max_fill = self.fillable;
                    // O(1) bound by monotonicity of
                    // percent_to_count (see Python comment).
                    let mut lo_total = filled;
                    let hi_total = filled + max_fill;
                    if *p > 0 {
                        lo_total = lo_total.max(1);
                    }
                    if lo_total > hi_total {
                        return false;
                    }
                    let possible = if *p == 0 {
                        match op.as_str() {
                            "==" => observed == 0,
                            ">=" => true,
                            _ => observed == 0, // "<="
                        }
                    } else if op == "==" {
                        percent_to_count(*p, lo_total) <= observed + max_v
                            && percent_to_count(*p, hi_total) >= observed
                    } else if op == ">=" {
                        percent_to_count(*p, lo_total) <= observed + max_v
                    } else {
                        // "<="
                        observed <= percent_to_count(*p, hi_total)
                    };
                    if !possible {
                        return false;
                    }
                }
                Compiled::Mixed {
                    pidx1,
                    n1,
                    pidx2,
                    p2,
                    same_value,
                } => {
                    let observed1 = self.obs[*pidx1];
                    if observed1 > *n1 || observed1 + self.can_hold[*pidx1] < *n1 {
                        return false;
                    }
                    let observed2 = self.obs[*pidx2];
                    let max_v2 = self.can_hold[*pidx2];
                    let max_fill = self.fillable;
                    let lo_rest = (filled - n1).max(0);
                    let hi_rest = filled + max_fill - n1;
                    if hi_rest < lo_rest {
                        return false;
                    }
                    let possible = if *same_value {
                        // Leaf checker decides; pruning here assumed
                        // value2 cells are in the remainder.
                        true
                    } else if *p2 == 0 {
                        observed2 == 0
                    } else {
                        percent_to_count(*p2, lo_rest) <= observed2 + max_v2
                            && percent_to_count(*p2, hi_rest) >= observed2
                    };
                    if !possible {
                        return false;
                    }
                }
                Compiled::Adjacency {
                    ban,
                    first_is_color,
                    first_val,
                    second_is_color,
                    second_val,
                    direction,
                    radius,
                } => {
                    let neigh_lists = &self.neigh_by_dr[&(direction.clone(), *radius)];
                    for &pos in to_check {
                        let val = self.assignment[pos];
                        if val < 0 {
                            continue;
                        }
                        let first = if *first_is_color {
                            &self.val_color[val as usize]
                        } else {
                            &self.val_symbol[val as usize]
                        };
                        if first != first_val {
                            continue;
                        }
                        let neigh = &neigh_lists[pos];
                        if *ban {
                            for &nb in neigh {
                                let other = self.assignment[nb];
                                if other < 0 {
                                    continue;
                                }
                                let second = if *second_is_color {
                                    &self.val_color[other as usize]
                                } else {
                                    &self.val_symbol[other as usize]
                                };
                                if second == second_val {
                                    return false;
                                }
                            }
                        } else {
                            let mut all_decided = true;
                            let mut found = false;
                            for &nb in neigh {
                                let other = self.assignment[nb];
                                if other == MISSING {
                                    all_decided = false;
                                    break;
                                }
                                if other >= 0 {
                                    let second = if *second_is_color {
                                        &self.val_color[other as usize]
                                    } else {
                                        &self.val_symbol[other as usize]
                                    };
                                    if second == second_val {
                                        found = true;
                                    }
                                }
                            }
                            if all_decided && !found {
                                return false;
                            }
                        }
                    }
                }
                Compiled::Tiling => {
                    for &pos in to_check {
                        let val = self.assignment[pos];
                        if val < 0 {
                            continue;
                        }
                        for &partner in &self.tile_idx[pos] {
                            let other = self.assignment[partner];
                            if other < 0 {
                                continue;
                            }
                            if other != val {
                                return false;
                            }
                        }
                    }
                }
                Compiled::Construction { cells } => {
                    for &idx in cells {
                        if in_changed(idx) && self.assignment[idx] == -1 {
                            return false;
                        }
                    }
                }
                Compiled::Symmetry => {}
            }
        }
        true
    }

    fn build(&self) -> Drawing {
        let height = self.assignment.len() / self.width;
        let filled_blocks: Vec<Block> = self
            .assignment
            .iter()
            .enumerate()
            .filter(|(_, &val)| val >= 0)
            .map(|(idx, &val)| {
                Block::new(
                    idx % self.width,
                    idx / self.width,
                    self.val_color[val as usize].clone(),
                    self.val_symbol[val as usize].clone(),
                )
            })
            .collect();
        Drawing::from_cells(self.width, height, filled_blocks)
    }

    fn search(&mut self, i: usize) {
        self.nodes += 1;
        // Node budget ONLY bounds the search (Round 6).
        if self.nodes > self.node_budget {
            self.budget_hit = true;
            return;
        }
        if self.solutions.len() >= self.cap {
            return;
        }
        if i == self.order.len() {
            let drawing = self.build();
            // Checked form, not the panicking wrapper: an
            // `Err` (gate/checker drift) counts as NOT
            // satisfied, so it can never certify a solution.
            if self.rules.iter().all(|rule| {
                try_check_rule(rule, &drawing)
                    .map(|r| r.satisfied)
                    .unwrap_or(false)
            }) {
                self.solutions.push(drawing);
            }
            return;
        }
        let ci = self.order[i];
        for k in 0..self.class_domain_ids[ci].len() {
            if self.budget_hit || self.solutions.len() >= self.cap {
                return;
            }
            let val = self.class_domain_ids[ci][k];
            self.assign_class(ci, val);
            if self.partial_ok(ci) {
                self.search(i + 1);
            }
            self.unassign_class(ci, val);
        }
    }
}

/// Count satisfying drawings, capped at `cap`. Exhaustive
/// backtracking with monotone-safe pruning. `exhausted=false`
/// when a budget ran out first -- the count is then only a
/// lower bound. Panics on a rule kind with no checker
/// (Python raises `UnknownRuleKind`). Deterministic: fixed
/// variable order, fixed value order, bounded by the NODE
/// budget only (`time_budget_s` accepted, never cuts).
///
/// `ideal` (when given) only orders the search: each class's
/// domain tries the ideal's mapped value first. Pure ordering
/// heuristic -- it cannot change the count.
// Signature mirrors the Python original parameter-for-parameter;
// grouping into a struct would diverge from the ported API.
#[allow(clippy::too_many_arguments)]
pub fn count_solutions(
    rules: &[Rule],
    width: usize,
    height: usize,
    alphabet: &[String],
    colors: &[String],
    cap: usize,
    node_budget: u64,
    _time_budget_s: f64,
    ideal: Option<&Drawing>,
) -> CountOutcome {
    let t0 = Instant::now();
    // Degenerate/corrupt inputs: count 0, NOT exhausted (an
    // unproven lower bound), never a panic and never a verdict.
    // Previously width=0 panicked (division), an empty palette
    // "counted" the empty drawing as the unique solution, and
    // bogus rule parameters panicked at the leaf checker.
    let degenerate = |t0: Instant, reason: String| CountOutcome {
        count: 0,
        solutions: Vec::new(),
        nodes: 0,
        seconds: t0.elapsed().as_secs_f64(),
        exhausted: false,
        refusal: Some(reason),
    };
    // Declared setup bounds, decided before any setup work:
    // the node budget prices search nodes only, while setup
    // materialises per-cell/per-class structures and scans
    // palettes and rules quadratically (see MAX_COUNT_*).
    // A refusal is the existing degenerate channel plus a
    // typed reason -- count 0, not exhausted, never a verdict.
    let cells = width.checked_mul(height);
    let param_bytes: usize = rules
        .iter()
        .flat_map(|r| r.params.iter())
        .map(|(k, v)| k.len() + v.len())
        .sum();
    let refusal = if cells.is_none_or(|n| n > MAX_COUNT_CELLS) {
        Some(format!(
            "count grid {width}x{height} exceeds {MAX_COUNT_CELLS} cells; \
             setup is not priced by the node budget"
        ))
    } else if alphabet
        .len()
        .checked_mul(colors.len())
        .is_none_or(|n| n > MAX_COUNT_ALPHABET_PAIRS)
    {
        Some(format!(
            "count alphabet pairs {}x{} exceed {MAX_COUNT_ALPHABET_PAIRS}",
            alphabet.len(),
            colors.len()
        ))
    } else if rules.len() > MAX_COUNT_RULES {
        Some(format!(
            "count rule list of {} exceeds {MAX_COUNT_RULES} rules",
            rules.len()
        ))
    } else if param_bytes > MAX_COUNT_RULE_PARAM_BYTES {
        Some(format!(
            "count rule parameters of {param_bytes} bytes exceed \
             {MAX_COUNT_RULE_PARAM_BYTES}"
        ))
    } else if (cap as u128).min(node_budget as u128 + 1) * cells.unwrap_or(0) as u128
        > MAX_COUNT_SOLUTION_CELLS
    {
        Some(format!(
            "count cap {cap} on {} cells could store more than \
             {MAX_COUNT_SOLUTION_CELLS} solution cells",
            cells.unwrap_or(0)
        ))
    } else {
        None
    };
    if let Some(reason) = refusal {
        return degenerate(t0, reason);
    }
    if width == 0 || height == 0 || alphabet.is_empty() || colors.is_empty() || cap == 0 {
        return degenerate(
            t0,
            "degenerate count input (zero dimension, empty palette, or cap 0)".to_string(),
        );
    }
    for rule in rules {
        if validate_rule_params(rule).is_err() {
            return degenerate(
                t0,
                format!("rule kind {:?} has invalid parameters", rule.kind),
            );
        }
    }
    let alphabet_owned = dedup(alphabet);
    let colors_owned = dedup(colors);
    let alphabet = &alphabet_owned[..];
    let colors = &colors_owned[..];
    let (pairs, other_c, other_s) = domain_pairs(rules, alphabet, colors);
    let (mentioned_colors, mentioned_symbols, _, _) = mentioned_values(rules, alphabet, colors);
    let mut domain_values: Vec<Option<(String, String)>> = pairs.into_iter().map(Some).collect();
    domain_values.push(None);

    // Static value filter: some rules forbid a value
    // EVERYWHERE (see Python comment for soundness).
    let mut forbidden: Vec<(String, String)> = Vec::new();
    let forbid = |target: &str, value: &str, f: &mut Vec<(String, String)>| {
        let key = (target.to_string(), value.to_string());
        if !f.contains(&key) {
            f.push(key);
        }
    };
    for rule in rules {
        match rule.kind.as_str() {
            "count" => {
                if matches!(rule.get("op"), "==" | "<=") && int_param(rule, "n") == 0 {
                    forbid(rule.get("target"), rule.get("value"), &mut forbidden);
                }
            }
            "percentage" => {
                if matches!(rule.get("op"), "==" | "<=") && int_param(rule, "p") == 0 {
                    forbid(rule.get("target"), rule.get("value"), &mut forbidden);
                }
            }
            "mixed" => {
                if int_param(rule, "n1") == 0 {
                    forbid(rule.get("target"), rule.get("value1"), &mut forbidden);
                }
                // value1 == value2: value2 cells are the value1
                // cells, not the remainder, so p2 == 0 does not
                // forbid them (fuzz-found).
                if int_param(rule, "p2") == 0 && rule.get("value1") != rule.get("value2") {
                    forbid(rule.get("target"), rule.get("value2"), &mut forbidden);
                }
            }
            "equal_division" => {
                let target = rule.get("target");
                let listed: Vec<&str> = rule.get("values").split(',').collect();
                // Duplicate listed values: total counts duplicates
                // but per-value counts collapse, so unlisted filled
                // cells are required, not forbidden (fuzz-found).
                let mut distinct = listed.clone();
                distinct.sort();
                distinct.dedup();
                if distinct.len() == listed.len() {
                    let pool: &[String] = if target == "color" { colors } else { alphabet };
                    for value in pool {
                        if !listed.contains(&value.as_str()) {
                            forbid(target, value, &mut forbidden);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    if !forbidden.is_empty() {
        domain_values.retain(|v| match v {
            None => true,
            Some((c, s)) => {
                !forbidden.contains(&("color".to_string(), c.clone()))
                    && !forbidden.contains(&("symbol".to_string(), s.clone()))
            }
        });
    }

    let classes = symmetry_classes(rules, width, height);
    let mut cell_class: BTreeMap<(i64, i64), usize> = BTreeMap::new();
    for (i, members) in classes.iter().enumerate() {
        for &cell in members {
            cell_class.insert(cell, i);
        }
    }

    // Fixed values per class: position pins, exclusion empties,
    // pyramid cells forbid empty.
    let mut fixed: BTreeMap<usize, Option<(String, String)>> = BTreeMap::new();
    for rule in rules {
        if rule.kind == "position" {
            let pos = (int_param(rule, "x"), int_param(rule, "y"));
            let want = (
                rule.get("color").to_string(),
                rule.get("symbol").to_string(),
            );
            // Adversarial fuzz (independent.rs): a position rule
            // outside the grid, or pinning a colour/symbol outside
            // the passed alphabets, is unsatisfiable in the domain
            // -- count 0, not a panic / out-of-domain solution.
            // Valid generated tasks never contain one.
            if !colors.contains(&want.0) || !alphabet.contains(&want.1) {
                return CountOutcome {
                    count: 0,
                    solutions: vec![],
                    nodes: 0,
                    seconds: t0.elapsed().as_secs_f64(),
                    exhausted: true,
                    refusal: None,
                };
            }
            let Some(&ci) = cell_class.get(&pos) else {
                return CountOutcome {
                    count: 0,
                    solutions: vec![],
                    nodes: 0,
                    seconds: t0.elapsed().as_secs_f64(),
                    exhausted: true,
                    refusal: None,
                };
            };
            if let Some(existing) = fixed.get(&ci) {
                if existing.as_ref() != Some(&want) {
                    return CountOutcome {
                        count: 0,
                        solutions: vec![],
                        nodes: 0,
                        seconds: t0.elapsed().as_secs_f64(),
                        exhausted: true,
                        refusal: None,
                    };
                }
            }
            fixed.insert(ci, Some(want));
        } else if rule.kind == "exclusion" {
            for pos in rect_cells(
                (
                    int_param(rule, "x0"),
                    int_param(rule, "y0"),
                    int_param(rule, "x1"),
                    int_param(rule, "y1"),
                ),
                width as i64,
                height as i64,
            ) {
                let Some(&ci) = cell_class.get(&pos) else {
                    continue;
                };
                if let Some(existing) = fixed.get(&ci) {
                    if existing.is_some() {
                        return CountOutcome {
                            count: 0,
                            solutions: vec![],
                            nodes: 0,
                            seconds: t0.elapsed().as_secs_f64(),
                            exhausted: true,
                            refusal: None,
                        };
                    }
                }
                fixed.insert(ci, None);
            }
        }
    }
    let mut pyramid: Vec<(i64, i64)> = Vec::new();
    for rule in rules {
        if rule.kind == "construction" {
            // Checked twin, not the panicking wrapper: a
            // construction rule with a huge `rows` passes
            // `validate_rule_params` (canonical ints only) but
            // its pyramid is above the engine cell bound.
            // That is degenerate/unproven, never a panic and
            // never a verdict (regression: rows=100000 used
            // to panic here, breaking this function's
            // degenerate-never-panic contract).
            let cells = match try_pyramid_cells(
                int_param(rule, "apex_x"),
                int_param(rule, "apex_y"),
                int_param(rule, "rows"),
            ) {
                Ok(cells) => cells,
                Err(_) => {
                    return degenerate(
                        t0,
                        "construction pyramid above the engine cell bound".to_string(),
                    )
                }
            };
            for cell in cells {
                if !pyramid.contains(&cell) {
                    pyramid.push(cell);
                }
            }
        }
    }

    let mut class_domain: Vec<Vec<Option<(String, String)>>> = Vec::new();
    for (i, members) in classes.iter().enumerate() {
        if let Some(v) = fixed.get(&i) {
            class_domain.push(vec![v.clone()]);
        } else {
            let mut values = domain_values.clone();
            if members.iter().any(|cell| pyramid.contains(cell)) {
                values.retain(|v| v.is_some());
            }
            class_domain.push(values);
        }
    }
    if class_domain.iter().any(|d| d.is_empty()) {
        return CountOutcome {
            count: 0,
            solutions: vec![],
            nodes: 0,
            seconds: t0.elapsed().as_secs_f64(),
            exhausted: true,
            refusal: None,
        };
    }

    // Ideal-first value ordering.
    if let Some(ideal) = ideal {
        for (i, members) in classes.iter().enumerate() {
            let (mx, my) = members[0];
            // Outer None: mapped value cannot be in the domain
            // (Python builds a tuple holding None, which never
            // matches a domain entry).
            let mapped: Option<Option<(String, String)>> = match ideal.at(mx as usize, my as usize)
            {
                None => Some(None),
                Some(block) => {
                    let color = if mentioned_colors.contains(&block.color) {
                        Some(block.color.clone())
                    } else {
                        other_c.clone()
                    };
                    let symbol = if mentioned_symbols.contains(&block.symbol) {
                        Some(block.symbol.clone())
                    } else {
                        other_s.clone()
                    };
                    match (color, symbol) {
                        (Some(c), Some(s)) => Some(Some((c, s))),
                        _ => None,
                    }
                }
            };
            if let Some(mapped) = mapped {
                let dom = &mut class_domain[i];
                if let Some(pos) = dom.iter().position(|v| *v == mapped) {
                    let v = dom.remove(pos);
                    dom.insert(0, v);
                }
            }
        }
    }

    // Variable order: smallest domain first, then largest
    // class, then first cell.
    let mut order: Vec<usize> = (0..classes.len()).collect();
    order.sort_by(|&a, &b| {
        (
            class_domain[a].len(),
            std::cmp::Reverse(classes[a].len()),
            classes[a][0],
        )
            .cmp(&(
                class_domain[b].len(),
                std::cmp::Reverse(classes[b].len()),
                classes[b][0],
            ))
    });

    // Integer encoding for the hot path.
    let n_cells = width * height;
    let cell_idx = |x: i64, y: i64| -> usize { (y as usize) * width + x as usize };

    // First-seen order is part of the encoding; the set/map only
    // replace the O(pairs^2) `contains` scan and the linear
    // `position()` lookup per class-domain entry.
    let mut all_pairs: Vec<(String, String)> = Vec::new();
    let mut seen_pairs: BTreeSet<&(String, String)> = BTreeSet::new();
    for dom in &class_domain {
        for pair in dom.iter().flatten() {
            if seen_pairs.insert(pair) {
                all_pairs.push(pair.clone());
            }
        }
    }
    let pair_ids: BTreeMap<&(String, String), i64> = all_pairs
        .iter()
        .enumerate()
        .map(|(i, pair)| (pair, i as i64))
        .collect();
    let pair_to_id = |pair: &(String, String)| -> i64 { pair_ids[pair] };
    let val_color: Vec<String> = all_pairs.iter().map(|p| p.0.clone()).collect();
    let val_symbol: Vec<String> = all_pairs.iter().map(|p| p.1.clone()).collect();
    let class_domain_ids: Vec<Vec<i64>> = class_domain
        .iter()
        .map(|dom| {
            dom.iter()
                .map(|v| match v {
                    None => -1,
                    Some(pair) => pair_to_id(pair),
                })
                .collect()
        })
        .collect();

    let class_cells_idx: Vec<Vec<usize>> = classes
        .iter()
        .map(|members| members.iter().map(|&(x, y)| cell_idx(x, y)).collect())
        .collect();

    // Neighbour lists per (direction, radius); tiling partners.
    let mut neigh_by_dr: BTreeMap<(String, i64), Vec<Vec<usize>>> = BTreeMap::new();
    for direction in ["any", "left", "right"] {
        for radius in [1i64, 2] {
            let mut per_cell: Vec<Vec<usize>> = Vec::new();
            for y in 0..height as i64 {
                for x in 0..width as i64 {
                    // Direction/radius are literals and bounds
                    // were checked positive at entry, so this
                    // cannot error today; if it ever does, the
                    // degenerate outcome is the typed refusal,
                    // not a panic.
                    let neighbours = match engine_rules::rules::cells_in_direction(
                        width as i64,
                        height as i64,
                        x,
                        y,
                        radius,
                        direction,
                    ) {
                        Ok(neighbours) => neighbours,
                        Err(_) => {
                            return degenerate(t0, "neighbour construction failed".to_string())
                        }
                    };
                    per_cell.push(
                        neighbours
                            .into_iter()
                            .map(|(nx, ny)| cell_idx(nx, ny))
                            .collect(),
                    );
                }
            }
            neigh_by_dr.insert((direction.to_string(), radius), per_cell);
        }
    }
    let mut tile_idx: Vec<Vec<usize>> = vec![Vec::new(); n_cells];
    for rule in rules {
        if rule.kind != "tiling" {
            continue;
        }
        let (px, py) = (int_param(rule, "period_x"), int_param(rule, "period_y"));
        for y in 0..height as i64 {
            for x in 0..width as i64 {
                for (ox, oy) in [(px, 0), (0, py), (px, py)] {
                    // Checked: a forged period near i64::MAX
                    // has no in-grid partner, it does not
                    // overflow-panic (partial_ok already
                    // checks the same arithmetic).
                    let Some((nx, ny)) = x.checked_add(ox).zip(y.checked_add(oy)) else {
                        continue;
                    };
                    if nx >= 0 && nx < width as i64 && ny >= 0 && ny < height as i64 {
                        let (a, b) = (cell_idx(x, y), cell_idx(nx, ny));
                        if !tile_idx[a].contains(&b) {
                            tile_idx[a].push(b);
                        }
                        if !tile_idx[b].contains(&a) {
                            tile_idx[b].push(a);
                        }
                    }
                }
            }
        }
    }

    // Per-class pairwise check set, computed once.
    let mut class_check_idx: Vec<Vec<usize>> = Vec::new();
    let mut class_changed_idx: Vec<Vec<usize>> = Vec::new();
    for idxs in &class_cells_idx {
        // Collect then sort+dedup: the old `contains` scan made
        // building each check set quadratic in its size; the
        // stored order was the sorted order either way.
        let mut check_set: Vec<usize> = idxs.clone();
        for &idx in idxs {
            for per_cell in neigh_by_dr.values() {
                check_set.extend_from_slice(&per_cell[idx]);
            }
            check_set.extend_from_slice(&tile_idx[idx]);
        }
        check_set.sort_unstable();
        check_set.dedup();
        class_check_idx.push(check_set);
        let mut changed = idxs.clone();
        changed.sort();
        class_changed_idx.push(changed);
    }

    // Pair index for the incremental counters, insertion order
    // as in Python.
    let mut pair_index: Vec<(String, String)> = Vec::new();
    let pair_idx_of = |target: &str, value: &str, pi: &mut Vec<(String, String)>| {
        let key = (target.to_string(), value.to_string());
        match pi.iter().position(|k| *k == key) {
            Some(i) => i,
            None => {
                pi.push(key);
                pi.len() - 1
            }
        }
    };
    for rule in rules {
        match rule.kind.as_str() {
            "count" | "percentage" => {
                pair_idx_of(rule.get("target"), rule.get("value"), &mut pair_index);
            }
            "mixed" => {
                pair_idx_of(rule.get("target"), rule.get("value1"), &mut pair_index);
                pair_idx_of(rule.get("target"), rule.get("value2"), &mut pair_index);
            }
            "equal_division" => {
                for v in rule.get("values").split(',') {
                    pair_idx_of(rule.get("target"), v, &mut pair_index);
                }
            }
            _ => {}
        }
    }
    let n_pairs = pair_index.len();
    let lookup_pair = |target: &str, value: &str| -> i64 {
        pair_index
            .iter()
            .position(|k| k.0 == target && k.1 == value)
            .map(|i| i as i64)
            .unwrap_or(-1)
    };
    let val_color_pair: Vec<i64> = val_color.iter().map(|c| lookup_pair("color", c)).collect();
    let val_symbol_pair: Vec<i64> = val_symbol
        .iter()
        .map(|s| lookup_pair("symbol", s))
        .collect();

    let mut compiled: Vec<Compiled> = Vec::new();
    for rule in rules {
        match rule.kind.as_str() {
            "count" => compiled.push(Compiled::Count {
                pidx: lookup_pair(rule.get("target"), rule.get("value")) as usize,
                n: int_param(rule, "n"),
                op: rule.get("op").to_string(),
            }),
            "percentage" => compiled.push(Compiled::Percentage {
                pidx: lookup_pair(rule.get("target"), rule.get("value")) as usize,
                p: int_param(rule, "p"),
                op: rule.get("op").to_string(),
            }),
            "mixed" => compiled.push(Compiled::Mixed {
                pidx1: lookup_pair(rule.get("target"), rule.get("value1")) as usize,
                n1: int_param(rule, "n1"),
                pidx2: lookup_pair(rule.get("target"), rule.get("value2")) as usize,
                p2: int_param(rule, "p2"),
                same_value: rule.get("value1") == rule.get("value2"),
            }),
            "equal_division" => compiled.push(Compiled::EqualDivision {
                pidxs: rule
                    .get("values")
                    .split(',')
                    .map(|v| lookup_pair(rule.get("target"), v) as usize)
                    .collect(),
                each: int_param(rule, "each"),
            }),
            "adjacency_ban" | "adjacency_require" => {
                let (first_kind, first_val) = partition_side(rule.get("first"));
                let (second_kind, second_val) = partition_side(rule.get("second"));
                compiled.push(Compiled::Adjacency {
                    ban: rule.kind == "adjacency_ban",
                    first_is_color: first_kind == "color",
                    first_val: first_val.to_string(),
                    second_is_color: second_kind == "color",
                    second_val: second_val.to_string(),
                    direction: rule.get("direction").to_string(),
                    radius: int_param(rule, "radius"),
                });
            }
            "position" => {
                let want = (
                    rule.get("color").to_string(),
                    rule.get("symbol").to_string(),
                );
                compiled.push(Compiled::Position {
                    cell_idx: cell_idx(int_param(rule, "x"), int_param(rule, "y")),
                    value_id: pair_to_id(&want),
                });
            }
            "exclusion" => {
                let mut cells: Vec<usize> = rect_cells(
                    (
                        int_param(rule, "x0"),
                        int_param(rule, "y0"),
                        int_param(rule, "x1"),
                        int_param(rule, "y1"),
                    ),
                    width as i64,
                    height as i64,
                )
                .into_iter()
                .filter(|&(x, y)| x >= 0 && x < width as i64 && y >= 0 && y < height as i64)
                .map(|(x, y)| cell_idx(x, y))
                .collect();
                cells.sort();
                cells.dedup();
                compiled.push(Compiled::Exclusion { cells });
            }
            "construction" => {
                // Checked twin; over-bound pyramid is the
                // degenerate outcome (see the static-filter
                // site above), never the wrapper's panic.
                let pyramid = match try_pyramid_cells(
                    int_param(rule, "apex_x"),
                    int_param(rule, "apex_y"),
                    int_param(rule, "rows"),
                ) {
                    Ok(cells) => cells,
                    Err(_) => {
                        return degenerate(
                            t0,
                            "construction pyramid above the engine cell bound".to_string(),
                        )
                    }
                };
                let mut cells: Vec<usize> = pyramid
                    .into_iter()
                    .filter(|&(x, y)| x >= 0 && x < width as i64 && y >= 0 && y < height as i64)
                    .map(|(x, y)| cell_idx(x, y))
                    .collect();
                cells.sort();
                cells.dedup();
                compiled.push(Compiled::Construction { cells });
            }
            "symmetry" => compiled.push(Compiled::Symmetry),
            "tiling" => compiled.push(Compiled::Tiling),
            // Entry gate above returns the degenerate outcome
            // for any rule failing `validate_rule_params`
            // (unknown kind included) before compilation, so
            // this arm is unreachable through the gate. It is
            // the same degenerate refusal, not a panic and
            // never a skip: skipping an unknown rule would
            // under-count constraints and could certify a
            // non-unique task as unique, while degenerate is
            // unproven and certifies nothing.
            _other => return degenerate(t0, "rule kind has no counter encoding".to_string()),
        }
    }

    // Incremental counters.
    let mut class_possible_idx: Vec<Vec<usize>> = Vec::new();
    for ids in &class_domain_ids {
        let mut possible: Vec<usize> = Vec::new();
        for &vid in ids {
            if vid < 0 {
                continue;
            }
            let pc = val_color_pair[vid as usize];
            if pc >= 0 && !possible.contains(&(pc as usize)) {
                possible.push(pc as usize);
            }
            let ps = val_symbol_pair[vid as usize];
            if ps >= 0 && !possible.contains(&(ps as usize)) {
                possible.push(ps as usize);
            }
        }
        possible.sort();
        class_possible_idx.push(possible);
    }
    let obs = vec![0i64; n_pairs];
    let mut can_hold = vec![0i64; n_pairs];
    for (i, idxs) in class_cells_idx.iter().enumerate() {
        for &pidx in &class_possible_idx[i] {
            can_hold[pidx] += idxs.len() as i64;
        }
    }
    let class_can_fill: Vec<bool> = class_domain_ids
        .iter()
        .map(|ids| ids.iter().any(|&vid| vid >= 0))
        .collect();
    let mut fillable: i64 = 0;
    for (i, idxs) in class_cells_idx.iter().enumerate() {
        if class_can_fill[i] {
            fillable += idxs.len() as i64;
        }
    }

    let mut counter = Counter {
        rules: rules.to_vec(),
        width,
        cap,
        node_budget,
        order,
        class_domain_ids,
        class_cells_idx,
        class_check_idx,
        class_changed_idx,
        class_possible_idx,
        class_can_fill,
        neigh_by_dr,
        tile_idx,
        compiled,
        val_color,
        val_symbol,
        val_color_pair,
        val_symbol_pair,
        obs,
        can_hold,
        fillable,
        filled_now: 0,
        assignment: vec![MISSING; n_cells],
        solutions: Vec::new(),
        nodes: 0,
        budget_hit: false,
    };
    // Recursion depth is the class count; on a large grid that
    // can exceed a test thread's stack (Python hits its
    // recursion limit there). Run deep searches on a big-stack
    // scoped thread so the search itself, not the stack,
    // decides; shallow searches (the common case) run inline.
    if counter.order.len() <= 256 {
        counter.search(0);
        let exhausted = !counter.budget_hit && counter.solutions.len() < cap;
        return CountOutcome {
            count: counter.solutions.len(),
            solutions: counter.solutions,
            nodes: counter.nodes,
            seconds: t0.elapsed().as_secs_f64(),
            exhausted,
            refusal: None,
        };
    }
    let counter = std::thread::scope(|scope| {
        match std::thread::Builder::new()
            .stack_size(512 * 1024 * 1024)
            .spawn_scoped(scope, move || {
                counter.search(0);
                counter
            }) {
            Ok(handle) => Some(
                handle
                    .join()
                    .unwrap_or_else(|e| std::panic::resume_unwind(e)),
            ),
            // Spawn failed (OS resource): the counter is lost
            // with the un-run closure, and running the deep
            // search inline risks a stack-overflow abort, which
            // is strictly worse. Report through the existing
            // degenerate channel below (count 0, NOT exhausted:
            // an unproven lower bound, never a verdict) instead
            // of panicking.
            Err(_) => None,
        }
    });
    let Some(counter) = counter else {
        return degenerate(t0, "deep-search thread spawn failed".to_string());
    };
    let exhausted = !counter.budget_hit && counter.solutions.len() < cap;
    CountOutcome {
        count: counter.solutions.len(),
        solutions: counter.solutions,
        nodes: counter.nodes,
        seconds: t0.elapsed().as_secs_f64(),
        // Exact only when the search ran to completion: hitting
        // the cap means the count is a LOWER BOUND.
        exhausted,
        refusal: None,
    }
}

/// [`count_solutions`] with Python's defaults (cap 2, default
/// budgets, no ideal ordering).
pub fn count_solutions_default(
    rules: &[Rule],
    width: usize,
    height: usize,
    alphabet: &[String],
    colors: &[String],
) -> CountOutcome {
    count_solutions(
        rules,
        width,
        height,
        alphabet,
        colors,
        2,
        DEFAULT_NODE_BUDGET,
        DEFAULT_TIME_BUDGET_S,
        None,
    )
}

// ---------------------------------------------------------------------------
// Freedom analysis (unmentioned-attribute collapse)
// ---------------------------------------------------------------------------

/// Cells that must change together with `cell` when one of its
/// attributes is swapped: the closure under mirror orbits
/// (symmetry rules) and filled shifted partners (tiling
/// rules). Python `_freedom_orbit`.
fn freedom_orbit(cell: (i64, i64), ideal: &Drawing, rules: &[Rule]) -> Vec<(i64, i64)> {
    let (width, height) = (ideal.width as i64, ideal.height as i64);
    let filled: std::collections::HashSet<(i64, i64)> = ideal
        .filled_cells()
        .iter()
        .map(|b| (b.x as i64, b.y as i64))
        .collect();
    let mut orbit: Vec<(i64, i64)> = vec![cell];
    let mut in_orbit: std::collections::HashSet<(i64, i64)> =
        std::collections::HashSet::from([cell]);
    let mut stack: Vec<(i64, i64)> = vec![cell];
    while let Some((x, y)) = stack.pop() {
        let mut linked: Vec<(i64, i64)> = Vec::new();
        for rule in rules {
            if rule.kind == "symmetry" {
                let axis = rule.get("axis");
                let axes: Vec<&str> = if axis == "both" {
                    vec!["vertical", "horizontal"]
                } else {
                    vec![axis]
                };
                for ax in axes {
                    linked.push(if ax == "vertical" {
                        (width - 1 - x, y)
                    } else {
                        (x, height - 1 - y)
                    });
                }
            } else if rule.kind == "tiling" {
                let (px, py) = (int_param(rule, "period_x"), int_param(rule, "period_y"));
                // Checked negation/addition: a forged period
                // at i64::MIN/MAX has no in-grid partner, it
                // does not overflow-panic.
                let offsets = [
                    (Some(px), Some(0)),
                    (Some(0), Some(py)),
                    (Some(px), Some(py)),
                    (px.checked_neg(), Some(0)),
                    (Some(0), py.checked_neg()),
                    (px.checked_neg(), py.checked_neg()),
                ];
                for (ox, oy) in offsets {
                    let Some((nx, ny)) = ox
                        .and_then(|ox| x.checked_add(ox))
                        .zip(oy.and_then(|oy| y.checked_add(oy)))
                    else {
                        continue;
                    };
                    if nx >= 0 && nx < width && ny >= 0 && ny < height && filled.contains(&(nx, ny))
                    {
                        linked.push((nx, ny));
                    }
                }
            }
        }
        for nxt in linked {
            if in_orbit.insert(nxt) {
                orbit.push(nxt);
                stack.push(nxt);
            }
        }
    }
    orbit.sort();
    orbit
}

/// A second real solution built from the ideal by swapping one
/// unmentioned attribute on a whole freedom orbit, or None.
/// `Err` mirrors Python's AssertionError when the witness
/// violates a rule (the reduced-domain argument is broken).
fn freedom_witness(
    ideal: &Drawing,
    rules: &[Rule],
    alphabet: &[String],
    colors: &[String],
) -> Result<Option<Drawing>, String> {
    let (mentioned_colors, mentioned_symbols, _, _) = mentioned_values(rules, alphabet, colors);
    let unmentioned_colors: Vec<&String> = colors
        .iter()
        .filter(|c| !mentioned_colors.contains(c))
        .collect();
    let unmentioned_symbols: Vec<&String> = alphabet
        .iter()
        .filter(|s| !mentioned_symbols.contains(s))
        .collect();
    let spec: BTreeMap<(i64, i64), (String, String)> = ideal
        .filled_cells()
        .iter()
        .map(|b| {
            (
                (b.x as i64, b.y as i64),
                (b.color.clone(), b.symbol.clone()),
            )
        })
        .collect();
    let build = |changed: &BTreeMap<(i64, i64), (String, String)>| -> Drawing {
        Drawing::from_cells(
            ideal.width,
            ideal.height,
            changed
                .iter()
                .map(|(&(x, y), (c, s))| Block::new(x as usize, y as usize, c.clone(), s.clone()))
                .collect::<Vec<_>>(),
        )
    };
    for block in ideal.filled_cells() {
        if unmentioned_colors.contains(&&block.color) && unmentioned_colors.len() >= 2 {
            let Some(alt) = unmentioned_colors
                .iter()
                .find(|c| c.as_str() != block.color)
                .map(|c| c.to_string())
            else {
                continue;
            };
            let mut changed = spec.clone();
            for pos in freedom_orbit((block.x as i64, block.y as i64), ideal, rules) {
                if let Some(entry) = changed.get_mut(&pos) {
                    entry.0 = alt.clone();
                }
            }
            let witness = build(&changed);
            if rules.iter().all(|r| {
                try_check_rule(r, &witness)
                    .map(|v| v.satisfied)
                    .unwrap_or(false)
            }) {
                return Ok(Some(witness));
            }
            return Err("freedom witness violates a rule: the reduced-domain \
                 argument is broken for this rule set"
                .to_string());
        }
        if unmentioned_symbols.contains(&&block.symbol) && unmentioned_symbols.len() >= 2 {
            let Some(alt) = unmentioned_symbols
                .iter()
                .find(|s| s.as_str() != block.symbol)
                .map(|s| s.to_string())
            else {
                continue;
            };
            let mut changed = spec.clone();
            for pos in freedom_orbit((block.x as i64, block.y as i64), ideal, rules) {
                if let Some(entry) = changed.get_mut(&pos) {
                    entry.1 = alt.clone();
                }
            }
            let witness = build(&changed);
            if rules.iter().all(|r| {
                try_check_rule(r, &witness)
                    .map(|v| v.satisfied)
                    .unwrap_or(false)
            }) {
                return Ok(Some(witness));
            }
            return Err("freedom witness violates a rule: the reduced-domain \
                 argument is broken for this rule set"
                .to_string());
        }
    }
    Ok(None)
}

/// The ideal mapped into the reduced domain: unmentioned
/// attributes replaced by their representatives.
fn mapped_ideal(
    ideal: &Drawing,
    rules: &[Rule],
    alphabet: &[String],
    colors: &[String],
) -> Option<Drawing> {
    let (mentioned_colors, mentioned_symbols, other_c, other_s) =
        mentioned_values(rules, alphabet, colors);
    let mut blocks: Vec<Block> = Vec::new();
    for b in ideal.filled_cells() {
        let color = if mentioned_colors.contains(&b.color) {
            b.color.clone()
        } else {
            // No representative: ideal value outside the palette.
            other_c.clone()?
        };
        let symbol = if mentioned_symbols.contains(&b.symbol) {
            b.symbol.clone()
        } else {
            other_s.clone()?
        };
        blocks.push(Block::new(b.x, b.y, color, symbol));
    }
    Some(Drawing::from_cells(ideal.width, ideal.height, blocks))
}

/// Whether the exhaustive counter can still decide this grid +
/// rule set (mirrors `engine/drawing.py`
/// `_uniqueness_attemptable` bounds).
fn enumeration_feasible(rules: &[Rule], width: usize, height: usize) -> bool {
    // Checked: a forged huge grid must read as "not feasible",
    // never overflow-panic (debug) or wrap to a small cell
    // count that looks enumerable (release).
    let Some(n_cells) = width.checked_mul(height) else {
        return false;
    };
    if n_cells <= 25 {
        return true;
    }
    if symmetry_classes(rules, width, height).len() <= 12 {
        return true;
    }
    if n_cells <= 49 && rules.iter().any(|r| r.kind == "tiling") {
        return true;
    }
    false
}

/// Decide whether the rule set admits exactly one drawing.
/// Propagation is tried FIRST (plain fixpoint, no probing);
/// where enumeration can still decide, its verdict is the one
/// reported; where it cannot, a propagation proof is reported
/// (method "propagation"). `Err` mirrors Python raising
/// ValueError when the ideal itself violates a rule, and the
/// AssertionError when the counter finds 0 solutions although
/// the ideal satisfies every rule. `time_budget_s` is accepted
/// but never cuts the count (Round 6 determinism).
// Signature mirrors the Python original parameter-for-parameter;
// grouping into a struct would diverge from the ported API.
#[allow(clippy::too_many_arguments)]
pub fn check_uniqueness(
    rules: &[Rule],
    ideal: &Drawing,
    width: usize,
    height: usize,
    alphabet: &[String],
    colors: &[String],
    cap: usize,
    node_budget: u64,
    time_budget_s: f64,
) -> Result<UniquenessReport, String> {
    // Hard gate guards: a certificate must never pass for an
    // empty/degenerate or corrupt task, and corrupt inputs are a
    // clean Err, never a panic. Previously an ideal outside the
    // palette, or with dimensions differing from the counted
    // grid, could be certified "exhaustive" unique.
    if rules.is_empty() {
        return Err("uniqueness check needs at least one rule".to_string());
    }
    if ideal.n_filled() == 0 {
        return Err("uniqueness check needs a non-empty ideal".to_string());
    }
    if width == 0 || height == 0 || ideal.width != width || ideal.height != height {
        return Err(format!(
            "ideal dimensions {}x{} do not match the checked grid {width}x{height}",
            ideal.width, ideal.height
        ));
    }
    if alphabet.is_empty() || colors.is_empty() {
        return Err("uniqueness check needs non-empty alphabets".to_string());
    }
    if cap < 2 {
        return Err(
            "uniqueness check needs cap >= 2 to distinguish unique from not-unique".to_string(),
        );
    }
    for rule in rules {
        validate_rule_params(rule)?;
    }
    let alphabet_owned = dedup(alphabet);
    let colors_owned = dedup(colors);
    let alphabet = &alphabet_owned[..];
    let colors = &colors_owned[..];
    for block in ideal.filled_cells() {
        if block.x >= width || block.y >= height {
            return Err("ideal holds a block outside the checked grid".to_string());
        }
        if !colors.contains(&block.color) || !alphabet.contains(&block.symbol) {
            return Err(format!(
                "ideal value {}:{} is outside the checked alphabets",
                block.color, block.symbol
            ));
        }
    }
    let bad: Vec<String> = rules
        .iter()
        .filter_map(|r| match try_check_rule(r, ideal) {
            Ok(v) if !v.satisfied => Some(format!("{}: {}", v.rule_id, v.evidence)),
            Ok(_) => None,
            Err(e) => Some(e),
        })
        .collect();
    if !bad.is_empty() {
        return Err(format!(
            "ideal drawing violates its own rules: {}",
            bad.join("; ")
        ));
    }
    let frac = position_rule_fraction(rules);
    let t_prop = Instant::now();
    let prop_result = prove_unique(rules, ideal, width, height, colors, alphabet, false);
    let prop_seconds = t_prop.elapsed().as_secs_f64();
    if prop_result.status == "proven" && !enumeration_feasible(rules, width, height) {
        let mut report = UniquenessReport::new(
            true,
            "propagation",
            format!(
                "exactly one satisfying drawing, proven by deterministic \
                 forced propagation in {} steps, {prop_seconds:.2}s",
                prop_result.n_steps
            ),
        );
        report.nodes = prop_result.n_steps as u64;
        report.seconds = prop_seconds;
        report.position_rule_fraction = frac;
        return Ok(report);
    }
    let outcome = count_solutions(
        rules,
        width,
        height,
        alphabet,
        colors,
        cap,
        node_budget,
        time_budget_s,
        Some(ideal),
    );
    let frac = position_rule_fraction(rules);
    // Two or more distinct satisfying drawings prove
    // non-unique whether or not the search exhausted.
    if outcome.count >= 2 {
        let mapped = mapped_ideal(ideal, rules, alphabet, colors);
        let second = outcome
            .solutions
            .iter()
            .find(|s| Some(*s) != mapped.as_ref())
            .unwrap_or(&outcome.solutions[0])
            .clone();
        let mut report = UniquenessReport::new(
            false,
            "not-unique",
            format!(
                "{}+ satisfying drawings found (capped at {cap}) in {} \
                 nodes, {:.2}s; a second solution differs from the ideal",
                outcome.count, outcome.nodes, outcome.seconds
            ),
        );
        report.second_solution = Some(second);
        report.nodes = outcome.nodes;
        report.seconds = outcome.seconds;
        report.position_rule_fraction = frac;
        return Ok(report);
    }
    if !outcome.exhausted {
        let mut report = UniquenessReport::new(
            false,
            "unproven",
            match &outcome.refusal {
                Some(reason) => format!("exhaustive check unproven: refused: {reason}"),
                None => format!(
                    "exhaustive check unproven: budget hit after {} nodes in \
                     {:.2}s (cap {cap} solutions, found {})",
                    outcome.nodes, outcome.seconds, outcome.count
                ),
            },
        );
        report.nodes = outcome.nodes;
        report.seconds = outcome.seconds;
        report.position_rule_fraction = frac;
        return Ok(report);
    }
    if outcome.count == 0 {
        return Err("uniqueness counter found 0 solutions although the ideal \
             satisfies every rule: the counter is broken for this rule set"
            .to_string());
    }
    // Exactly one domain solution: check the freedom collapse.
    if let Some(witness) = freedom_witness(ideal, rules, alphabet, colors)? {
        let mut report = UniquenessReport::new(
            false,
            "not-unique",
            "exactly one domain solution, but a second real drawing \
             exists: an unmentioned attribute of the ideal can be \
             swapped without breaking any rule"
                .to_string(),
        );
        report.second_solution = Some(witness);
        report.nodes = outcome.nodes;
        report.seconds = outcome.seconds;
        report.position_rule_fraction = frac;
        return Ok(report);
    }
    let mut report = UniquenessReport::new(
        true,
        "exhaustive",
        format!(
            "exactly one satisfying drawing, proven by exhaustive \
             enumeration in {} nodes, {:.2}s",
            outcome.nodes, outcome.seconds
        ),
    );
    report.nodes = outcome.nodes;
    report.seconds = outcome.seconds;
    report.position_rule_fraction = frac;
    Ok(report)
}

/// [`check_uniqueness`] with Python's defaults (cap 2, default
/// budgets).
pub fn check_uniqueness_default(
    rules: &[Rule],
    ideal: &Drawing,
    width: usize,
    height: usize,
    alphabet: &[String],
    colors: &[String],
) -> Result<UniquenessReport, String> {
    check_uniqueness(
        rules,
        ideal,
        width,
        height,
        alphabet,
        colors,
        2,
        DEFAULT_NODE_BUDGET,
        DEFAULT_TIME_BUDGET_S,
    )
}

/// [`check_uniqueness`] over the expanded domain (palette +
/// mentioned symbols + one fresh representative): the verdict
/// that matches an unconstrained prompt/scorer, where any
/// symbol may be used. See the module docs for the reduction
/// from the infinite symbol domain to this finite one.
// Signature mirrors [`check_uniqueness`].
#[allow(clippy::too_many_arguments)]
pub fn check_uniqueness_expanded(
    rules: &[Rule],
    ideal: &Drawing,
    width: usize,
    height: usize,
    alphabet: &[String],
    colors: &[String],
    cap: usize,
    node_budget: u64,
    time_budget_s: f64,
) -> Result<UniquenessReport, String> {
    let expanded = expanded_alphabet(alphabet, rules);
    check_uniqueness(
        rules,
        ideal,
        width,
        height,
        &expanded,
        colors,
        cap,
        node_budget,
        time_budget_s,
    )
}

// ---------------------------------------------------------------------------
// Pinning ratio
// ---------------------------------------------------------------------------

/// Share of the rule set that is per-cell `position` rules.
/// Uniqueness must come from interacting global rules, so this
/// must stay a minority (< 0.5).
pub fn position_rule_fraction(rules: &[Rule]) -> f64 {
    if rules.is_empty() {
        return 0.0;
    }
    let n_position = rules.iter().filter(|r| r.kind == "position").count();
    n_position as f64 / rules.len() as f64
}

/// True iff adding ONE more `position` rule to `rules` keeps
/// position rules a minority (< 0.5) of the rule set.
pub fn position_add_allowed(rules: &[Rule]) -> bool {
    let n_position = rules.iter().filter(|r| r.kind == "position").count();
    2 * (n_position + 1) < rules.len() + 1
}

// ---------------------------------------------------------------------------
// Confirmed tasks (benchmark policy, 2026-12-10)
// ---------------------------------------------------------------------------

/// True iff the (unique, method) pair *claims* a recognised
/// certificate. This field-level check is deliberately not
/// admission: a forged task can set both fields. Measurement
/// entry points must call [`verify_task_certificate`], which
/// re-runs the proof on the task itself.
pub fn is_confirmed_fields(unique: bool, uniqueness_method: &str) -> bool {
    unique && CONFIRMED_UNIQUENESS_METHODS.contains(&uniqueness_method)
}

/// Re-verify one core task's unique-ideal certificate from its
/// own rules, ideal, alphabets and symbol mode. The stored
/// `unique` flag and method label are treated as claims, never
/// as evidence: propagation claims are re-proven by forced
/// propagation (with probing, over the expanded alphabet in
/// unconstrained mode), exhaustive claims are re-counted, the
/// ideal must satisfy every rule, and any structural mismatch
/// (dimensions, empty alphabets/rules, ideal values outside
/// the declared alphabets in constrained mode) is a loud
/// refusal. This is the executable admission gate behind
/// Mohamed's no-exceptions rule; it proves uniqueness over the
/// task's rule set, while the separate question whether the
/// prompt text faithfully encodes those rules remains the
/// prompt-correspondence audit's job.
pub fn verify_task_certificate(task: &Task) -> Result<UniquenessReport, String> {
    // An empty method is the unlabelled claim a parsed canonical
    // description carries (UNIQUE yes, no method line); it is
    // admitted only if the re-proof below succeeds. Any other
    // unrecognised label is refused outright.
    if !task.unique
        || !(task.uniqueness_method.is_empty()
            || CONFIRMED_UNIQUENESS_METHODS.contains(&task.uniqueness_method.as_str()))
    {
        return Err(format!(
            "task {:?} carries no recognised unique-ideal certificate \
             (unique={}, uniqueness_method={:?}); refusing admission",
            task.task_id, task.unique, task.uniqueness_method
        ));
    }
    if task.width == 0
        || task.height == 0
        || task.ideal.width != task.width
        || task.ideal.height != task.height
    {
        return Err(format!(
            "task {:?} ideal dimensions {}x{} do not match task {}x{}",
            task.task_id, task.ideal.width, task.ideal.height, task.width, task.height
        ));
    }
    if task.rules.is_empty() || task.allowed_colors.is_empty() || task.allowed_symbols.is_empty() {
        return Err(format!(
            "task {:?} has empty rules or alphabets; no certificate can bind to it",
            task.task_id
        ));
    }
    // Empty ideal (hand-mutated past the constructor), duplicate
    // alphabet entries and duplicate rules are degenerate/corrupt:
    // duplicates dilute the position-rule fraction and the audit
    // denominator, and an empty ideal is not a task.
    if task.ideal.n_filled() == 0 {
        return Err(format!(
            "task {:?} ideal is empty; no certificate can bind to it",
            task.task_id
        ));
    }
    if dedup(&task.allowed_colors).len() != task.allowed_colors.len()
        || dedup(&task.allowed_symbols).len() != task.allowed_symbols.len()
    {
        return Err(format!(
            "task {:?} alphabets contain duplicates",
            task.task_id
        ));
    }
    {
        let mut identities: Vec<String> = task.rules.iter().map(rule_identity).collect();
        identities.sort();
        let n = identities.len();
        identities.dedup();
        if identities.len() != n {
            return Err(format!("task {:?} contains duplicate rules", task.task_id));
        }
    }
    for block in task.ideal.filled_cells() {
        if block.x >= task.width || block.y >= task.height {
            return Err(format!(
                "task {:?} ideal holds a block outside the grid",
                task.task_id
            ));
        }
    }
    if task.symbol_mode != "constrained" && task.symbol_mode != "unconstrained" {
        return Err(format!(
            "task {:?} has unknown symbol_mode {:?}",
            task.task_id, task.symbol_mode
        ));
    }
    for block in task.ideal.filled_cells() {
        if !task.allowed_colors.contains(&block.color) {
            return Err(format!(
                "task {:?} ideal uses undeclared colour {:?}",
                task.task_id, block.color
            ));
        }
        if task.symbol_mode == "constrained" && !task.allowed_symbols.contains(&block.symbol) {
            return Err(format!(
                "task {:?} ideal uses undeclared symbol {:?}",
                task.task_id, block.symbol
            ));
        }
    }
    let bad: Vec<String> = task
        .rules
        .iter()
        .filter_map(|r| match try_check_rule(r, &task.ideal) {
            Ok(v) if !v.satisfied => Some(format!("{}: {}", v.rule_id, v.evidence)),
            Ok(_) => None,
            Err(e) => Some(e),
        })
        .collect();
    if !bad.is_empty() {
        return Err(format!(
            "task {:?} ideal violates its own rules: {}",
            task.task_id,
            bad.join("; ")
        ));
    }
    let alphabet = if task.symbol_mode == "unconstrained" {
        expanded_alphabet(&task.allowed_symbols, &task.rules)
    } else {
        task.allowed_symbols.clone()
    };
    if task.uniqueness_method.starts_with("propagation") {
        let result = prove_unique(
            &task.rules,
            &task.ideal,
            task.width,
            task.height,
            &task.allowed_colors,
            &alphabet,
            true,
        );
        if result.status != "proven" {
            return Err(format!(
                "task {:?} propagation certificate does not re-prove \
                 (status={}); refusing admission",
                task.task_id, result.status
            ));
        }
        let mut report = UniquenessReport::new(
            true,
            &task.uniqueness_method,
            format!(
                "certificate re-verified by forced propagation in {} steps (scope: completeness claimed only for Horn/forced-cell encodings; stalled never means non-unique)",
                result.n_steps
            ),
        );
        report.nodes = result.n_steps as u64;
        report.position_rule_fraction = position_rule_fraction(&task.rules);
        return Ok(report);
    }
    let report = check_uniqueness(
        &task.rules,
        &task.ideal,
        task.width,
        task.height,
        &alphabet,
        &task.allowed_colors,
        2,
        DEFAULT_NODE_BUDGET,
        DEFAULT_TIME_BUDGET_S,
    )?;
    if !report.unique {
        return Err(format!(
            "task {:?} exhaustive certificate does not re-prove \
             (method={}, {}); refusing admission",
            task.task_id, report.method, report.detail
        ));
    }
    Ok(report)
}

/// True iff `task` is CONFIRMED by re-running its certificate
/// proof ([`verify_task_certificate`]), not by trusting its
/// stored flag/method fields.
pub fn is_confirmed(task: &Task) -> bool {
    verify_task_certificate(task).is_ok()
}

/// The confirmed tasks among `tasks`, in order. Only confirmed
/// tasks go into headline benchmark numbers.
pub fn filter_confirmed(tasks: &[Task]) -> Vec<&Task> {
    tasks.iter().filter(|task| is_confirmed(task)).collect()
}

// ---------------------------------------------------------------------------
// Discriminating rules
// ---------------------------------------------------------------------------

fn rule_holds(rule: &Rule, drawing: &Drawing) -> bool {
    // Checked form: an invalid rule does not hold (the
    // candidate is rejected by callers), never a panic and
    // never a silent pass.
    try_check_rule(rule, drawing)
        .map(|r| r.satisfied)
        .unwrap_or(false)
}

/// Python `_combinations_sorted`: combinations of the sorted
/// values, in itertools order.
fn combinations_sorted(values: &[String], n: usize) -> Vec<Vec<String>> {
    let mut sorted = values.to_vec();
    sorted.sort();
    fn rec(
        sorted: &[String],
        start: usize,
        n: usize,
        cur: &mut Vec<String>,
        out: &mut Vec<Vec<String>>,
    ) {
        if cur.len() == n {
            out.push(cur.clone());
            return;
        }
        for i in start..sorted.len() {
            cur.push(sorted[i].clone());
            rec(sorted, i + 1, n, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    rec(&sorted, 0, n, &mut Vec::new(), &mut out);
    out
}

fn side_matches(side: &str, block: &Block) -> bool {
    let (kind, value) = partition_side(side);
    (if kind == "color" {
        &block.color
    } else {
        &block.symbol
    }) == value
}

/// The ranked candidate list shared by [`find_discriminator`]
/// and [`find_discriminators`]: (rank, canonical text, rule),
/// sorted best-first.
// Signature mirrors the Python original parameter-for-parameter;
// grouping into a struct would diverge from the ported API.
#[allow(clippy::too_many_arguments)]
fn discriminator_candidates(
    ideal: &Drawing,
    other: &Drawing,
    existing_rules: &[Rule],
    width: usize,
    height: usize,
    alphabet: &[String],
    colors: &[String],
    shape_kind: &str,
) -> Vec<(i64, String, Rule)> {
    let existing: Vec<String> = existing_rules.iter().map(rule_identity).collect();
    let mut candidates: Vec<(i64, String, Rule)> = Vec::new();
    let offer = |rank: i64, rule: Rule, cands: &mut Vec<(i64, String, Rule)>| {
        let identity = rule_identity(&rule);
        if existing.contains(&identity) {
            return;
        }
        if !rule_holds(&rule, ideal) {
            return;
        }
        if rule_holds(&rule, other) {
            return;
        }
        cands.push((rank, identity, rule));
    };
    let is_symmetric = |drawing: &Drawing, axis: &str| -> bool {
        if axis == "both" {
            drawing.is_symmetric("vertical") && drawing.is_symmetric("horizontal")
        } else {
            drawing.is_symmetric(axis)
        }
    };

    // Rank 0 -- structural.
    for axis in ["vertical", "horizontal", "both"] {
        if is_symmetric(ideal, axis) && !is_symmetric(other, axis) {
            offer(
                0,
                Rule::from_pairs("symmetry", &[("axis", axis)]),
                &mut candidates,
            );
        }
    }
    for px in [1i64, 2, 3] {
        for py in [1i64, 2, 3] {
            if px >= width as i64 && py >= height as i64 {
                continue;
            }
            offer(
                0,
                Rule::from_pairs(
                    "tiling",
                    &[("period_x", &px.to_string()), ("period_y", &py.to_string())],
                ),
                &mut candidates,
            );
        }
    }
    if shape_kind == "pyramid" {
        let top = ideal.filled_cells().iter().map(|b| b.y).min();
        if let Some(top) = top {
            let top_cells: Vec<&Block> = ideal
                .filled_cells()
                .into_iter()
                .filter(|b| b.y == top)
                .collect();
            if top_cells.len() == 1 {
                let apex = top_cells[0];
                let mut rows: i64 = 0;
                loop {
                    let y = apex.y as i64 + rows;
                    let want: Vec<(i64, i64)> = (0..2 * rows + 1)
                        .map(|k| (apex.x as i64 - rows + k, y))
                        .collect();
                    let have: Vec<(i64, i64)> = ideal
                        .filled_cells()
                        .iter()
                        .filter(|b| b.y as i64 == y)
                        .map(|b| (b.x as i64, b.y as i64))
                        .collect();
                    if want.iter().all(|c| have.contains(c)) {
                        rows += 1;
                    } else {
                        break;
                    }
                }
                if rows >= 1 {
                    offer(
                        0,
                        Rule::from_pairs(
                            "construction",
                            &[
                                ("shape", "pyramid"),
                                ("apex_x", &apex.x.to_string()),
                                ("apex_y", &apex.y.to_string()),
                                ("rows", &rows.to_string()),
                            ],
                        ),
                        &mut candidates,
                    );
                }
            }
        }
    }

    // Rank 1 -- whole-multiset (equal division).
    for target in ["color", "symbol"] {
        let used = if target == "color" {
            ideal.colors_used()
        } else {
            ideal.symbols_used()
        };
        let pick = |v: &str| -> usize {
            if target == "color" {
                ideal.count_by_color(v)
            } else {
                ideal.count_by_symbol(v)
            }
        };
        for n_values in [2usize, 3] {
            if used.len() < n_values {
                continue;
            }
            for values in combinations_sorted(&used, n_values) {
                let counts: Vec<usize> = values.iter().map(|v| pick(v)).collect();
                if counts.iter().any(|&c| c != counts[0]) || counts[0] < 1 {
                    continue;
                }
                let each = counts[0];
                if each * n_values > ideal.n_filled() {
                    continue;
                }
                offer(
                    1,
                    Rule::from_pairs(
                        "equal_division",
                        &[
                            ("target", target),
                            ("values", &values.join(",")),
                            ("each", &each.to_string()),
                        ],
                    ),
                    &mut candidates,
                );
            }
        }
    }

    // Rank 2 -- counts / percentages / mixed.
    for target in ["color", "symbol"] {
        let used = if target == "color" {
            ideal.colors_used()
        } else {
            ideal.symbols_used()
        };
        let pick = |v: &str| -> usize {
            if target == "color" {
                ideal.count_by_color(v)
            } else {
                ideal.count_by_symbol(v)
            }
        };
        let mut pool: Vec<String> = used.clone();
        for v in if target == "color" { colors } else { alphabet } {
            if !pool.contains(v) {
                pool.push(v.clone());
            }
        }
        pool.sort();
        for value in &pool {
            let n = pick(value);
            offer(
                2,
                Rule::from_pairs(
                    "count",
                    &[
                        ("target", target),
                        ("value", value),
                        ("n", &n.to_string()),
                        ("op", "=="),
                    ],
                ),
                &mut candidates,
            );
            let total = ideal.n_filled();
            if total > 0 {
                for p in 1..100i64 {
                    if percent_to_count(p, total as i64) == n as i64 {
                        offer(
                            2,
                            Rule::from_pairs(
                                "percentage",
                                &[
                                    ("target", target),
                                    ("value", value),
                                    ("p", &p.to_string()),
                                    ("op", "=="),
                                ],
                            ),
                            &mut candidates,
                        );
                        break;
                    }
                }
            }
        }
        for value1 in &used {
            for value2 in &used {
                if value1 == value2 {
                    continue;
                }
                let n1 = pick(value1);
                let rest = ideal.n_filled() as i64 - n1 as i64;
                if rest <= 0 {
                    continue;
                }
                let n2 = pick(value2);
                for p2 in 1..100i64 {
                    if percent_to_count(p2, rest) == n2 as i64 {
                        offer(
                            2,
                            Rule::from_pairs(
                                "mixed",
                                &[
                                    ("target", target),
                                    ("value1", value1),
                                    ("n1", &n1.to_string()),
                                    ("value2", value2),
                                    ("p2", &p2.to_string()),
                                ],
                            ),
                            &mut candidates,
                        );
                        break;
                    }
                }
            }
        }
    }

    // Rank 3 -- adjacency.
    let mut sides: Vec<String> = Vec::new();
    for c in ideal.colors_used() {
        sides.push(format!("color:{c}"));
    }
    for s in ideal.symbols_used() {
        sides.push(format!("symbol:{s}"));
    }
    for c in other.colors_used() {
        let side = format!("color:{c}");
        if !sides.contains(&side) {
            sides.push(side);
        }
    }
    for s in other.symbols_used() {
        let side = format!("symbol:{s}");
        if !sides.contains(&side) {
            sides.push(side);
        }
    }
    sides.sort();
    sides.dedup();
    for first in &sides {
        // Vacuous on the ideal: the first side never appears.
        if !ideal.filled_cells().iter().any(|b| side_matches(first, b)) {
            continue;
        }
        for second in &sides {
            for direction in ["any", "left", "right"] {
                for radius in [1i64, 2] {
                    for kind in ["adjacency_ban", "adjacency_require"] {
                        offer(
                            3,
                            Rule::from_pairs(
                                kind,
                                &[
                                    ("first", first),
                                    ("second", second),
                                    ("direction", direction),
                                    ("radius", &radius.to_string()),
                                ],
                            ),
                            &mut candidates,
                        );
                    }
                }
            }
        }
    }

    // Rank 4 -- exclusion of a cell the other fills but the
    // ideal leaves empty.
    let ideal_filled: std::collections::HashSet<(usize, usize)> =
        ideal.filled_cells().iter().map(|b| (b.x, b.y)).collect();
    for block in other.filled_cells() {
        let pos = (block.x, block.y);
        if !ideal_filled.contains(&pos) {
            offer(
                4,
                Rule::from_pairs(
                    "exclusion",
                    &[
                        ("x0", &pos.0.to_string()),
                        ("y0", &pos.1.to_string()),
                        ("x1", &pos.0.to_string()),
                        ("y1", &pos.1.to_string()),
                    ],
                ),
                &mut candidates,
            );
        }
    }

    // Rank 5 -- position: LAST resort only.
    for block in ideal.filled_cells() {
        let other_block = other.at(block.x, block.y);
        let differs = match other_block {
            None => true,
            Some(o) => {
                (o.color.as_str(), o.symbol.as_str())
                    != (block.color.as_str(), block.symbol.as_str())
            }
        };
        if differs {
            offer(
                5,
                Rule::from_pairs(
                    "position",
                    &[
                        ("x", &block.x.to_string()),
                        ("y", &block.y.to_string()),
                        ("color", &block.color),
                        ("symbol", &block.symbol),
                    ],
                ),
                &mut candidates,
            );
        }
    }

    if candidates.is_empty() {
        return Vec::new();
    }
    candidates.sort_by(|a, b| (a.0, &a.1).cmp(&(b.0, &b.1)));
    candidates
}

/// One rule that holds on `ideal` and fails on `other`,
/// ranked structural first and per-cell `position` LAST.
/// None when no candidate discriminates the pair.
/// Deterministic.
// Signature mirrors the Python original parameter-for-parameter;
// grouping into a struct would diverge from the ported API.
#[allow(clippy::too_many_arguments)]
pub fn find_discriminator(
    ideal: &Drawing,
    other: &Drawing,
    existing_rules: &[Rule],
    width: usize,
    height: usize,
    alphabet: &[String],
    colors: &[String],
    shape_kind: &str,
) -> Option<Rule> {
    discriminator_candidates(
        ideal,
        other,
        existing_rules,
        width,
        height,
        alphabet,
        colors,
        shape_kind,
    )
    .into_iter()
    .next()
    .map(|(_, _, rule)| rule)
}

/// All discriminating rules, ranked best-first (same ranking
/// as [`find_discriminator`]).
// Signature mirrors the Python original parameter-for-parameter;
// grouping into a struct would diverge from the ported API.
#[allow(clippy::too_many_arguments)]
pub fn find_discriminators(
    ideal: &Drawing,
    other: &Drawing,
    existing_rules: &[Rule],
    width: usize,
    height: usize,
    alphabet: &[String],
    colors: &[String],
    shape_kind: &str,
) -> Vec<Rule> {
    discriminator_candidates(
        ideal,
        other,
        existing_rules,
        width,
        height,
        alphabet,
        colors,
        shape_kind,
    )
    .into_iter()
    .map(|(_, _, rule)| rule)
    .collect()
}

// ---------------------------------------------------------------------------
// The GENERATE -> CHECK -> ADD RULE loop
// ---------------------------------------------------------------------------

/// Run the loop: check uniqueness, and while a second solution
/// exists, add one discriminating rule and check again. The
/// discriminator added each round is CHOSEN BY MEASUREMENT:
/// the shortlist (best 2 per rank for ranks 0-2, best 1 per
/// rank for ranks 3-5) is scored by a density probe (counting
/// with each candidate added under a fixed node budget).
///
/// Returns the final rule list and the report; `unique` is
/// true only when the loop proved exactly one solution.
/// `global_only_unique` is computed at the end for a unique
/// task by re-running the check with every `position` rule
/// removed. Bounded by `max_additions` and the node budgets
/// alone -- never wall-clock (`loop_time_budget_s` accepted,
/// never ends the loop). `Err` mirrors Python raising from
/// [`check_uniqueness`].
// Signature mirrors the Python original parameter-for-parameter;
// grouping into a struct would diverge from the ported API.
#[allow(clippy::too_many_arguments)]
pub fn enforce_uniqueness(
    rules: &[Rule],
    ideal: &Drawing,
    width: usize,
    height: usize,
    alphabet: &[String],
    colors: &[String],
    shape_kind: &str,
    max_additions: usize,
    node_budget: u64,
    time_budget_s: f64,
    loop_time_budget_s: f64,
) -> Result<(Vec<Rule>, UniquenessReport), String> {
    enforce_uniqueness_impl(
        rules,
        ideal,
        width,
        height,
        alphabet,
        alphabet,
        None,
        colors,
        shape_kind,
        max_additions,
        node_budget,
        time_budget_s,
        loop_time_budget_s,
    )
}

/// [`enforce_uniqueness`] over the expanded domain: the loop
/// counts solutions over palette + mentioned symbols + one
/// fresh representative, so a `unique` verdict covers every
/// writable symbol, matching the unconstrained prompt ("any
/// symbol may be used") and scorer. Discriminators are drawn
/// from the palette alphabet and any candidate mentioning the
/// representative is forbidden (it must stay fresh). The
/// representative never appears in the issued rules, prompt,
/// or ideal.
// Signature mirrors [`enforce_uniqueness`].
#[allow(clippy::too_many_arguments)]
pub fn enforce_uniqueness_expanded(
    rules: &[Rule],
    ideal: &Drawing,
    width: usize,
    height: usize,
    alphabet: &[String],
    colors: &[String],
    shape_kind: &str,
    max_additions: usize,
    node_budget: u64,
    time_budget_s: f64,
    loop_time_budget_s: f64,
) -> Result<(Vec<Rule>, UniquenessReport), String> {
    let representative = fresh_novel_symbol(alphabet, rules);
    let expanded = expanded_alphabet(alphabet, rules);
    let (rules, mut report) = enforce_uniqueness_impl(
        rules,
        ideal,
        width,
        height,
        alphabet,
        &expanded,
        Some(&representative),
        colors,
        shape_kind,
        max_additions,
        node_budget,
        time_budget_s,
        loop_time_budget_s,
    )?;
    if report.unique {
        report.detail += &format!(
            "; uniqueness domain expanded with one fresh unmentioned \
             symbol representative ({representative}), so the claim \
             covers every writable symbol, not only the palette"
        );
    }
    Ok((rules, report))
}

/// The loop itself. `alphabet` is the palette discriminators
/// may mention; `check_alphabet` is the domain solutions are
/// counted over (equal to `alphabet` in constrained mode, the
/// expanded alphabet in unconstrained mode);
/// `forbidden_discriminator_symbol` is the fresh representative
/// no added rule may mention.
#[allow(clippy::too_many_arguments)]
fn enforce_uniqueness_impl(
    rules: &[Rule],
    ideal: &Drawing,
    width: usize,
    height: usize,
    alphabet: &[String],
    check_alphabet: &[String],
    forbidden_discriminator_symbol: Option<&str>,
    colors: &[String],
    shape_kind: &str,
    max_additions: usize,
    node_budget: u64,
    time_budget_s: f64,
    _loop_time_budget_s: f64,
) -> Result<(Vec<Rule>, UniquenessReport), String> {
    let mut rules: Vec<Rule> = rules.to_vec();
    let mut total_nodes: u64 = 0;
    let mut total_seconds: f64 = 0.0;
    let mut n_added: usize = 0;
    let mut report: UniquenessReport;
    loop {
        report = check_uniqueness(
            &rules,
            ideal,
            width,
            height,
            check_alphabet,
            colors,
            2,
            node_budget,
            time_budget_s,
        )?;
        total_nodes += report.nodes;
        total_seconds += report.seconds;
        report.nodes = total_nodes;
        report.seconds = total_seconds;
        report.n_added = n_added;
        report.position_rule_fraction = position_rule_fraction(&rules);
        if report.unique {
            break;
        }
        if report.method == "unproven" {
            report.detail += &format!(
                "; giving up after {n_added} added rule(s): the \
                 exhaustive check itself is infeasible"
            );
            break;
        }
        if report.second_solution.is_none() {
            report.detail += &format!("; giving up after {n_added} added rule(s)");
            break;
        }
        if n_added >= max_additions {
            report.detail +=
                &format!("; discriminator budget spent ({max_additions} added rule(s))");
            break;
        }
        let second = report.second_solution.clone().unwrap();
        let ranked: Vec<(i64, String, Rule)> = discriminator_candidates(
            ideal, &second, &rules, width, height, alphabet, colors, shape_kind,
        )
        .into_iter()
        .filter(|(_, _, rule)| match forbidden_discriminator_symbol {
            Some(sym) => !rule_mentions_symbol(rule, sym),
            None => true,
        })
        .collect();
        if ranked.is_empty() {
            report.detail +=
                &format!("; no discriminating rule found after {n_added} added rule(s)");
            break;
        }
        // Shortlist: best 2 per rank for ranks 0-2, best 1 per
        // rank for ranks 3-5. Position candidates are dropped
        // when adding one would breach the pinning cap.
        let limits: BTreeMap<i64, usize> = [(0, 2), (1, 2), (2, 2), (3, 1), (4, 1), (5, 1)]
            .into_iter()
            .collect();
        let mut seen_rank: BTreeMap<i64, usize> = BTreeMap::new();
        let mut shortlist: Vec<(i64, Rule)> = Vec::new();
        for (rank, _ident, rule) in ranked {
            if rule.kind == "position" && !position_add_allowed(&rules) {
                continue;
            }
            let seen = seen_rank.get(&rank).copied().unwrap_or(0);
            if seen < limits.get(&rank).copied().unwrap_or(0) {
                shortlist.push((rank, rule));
                seen_rank.insert(rank, seen + 1);
            }
        }
        if shortlist.is_empty() {
            report.detail += &format!(
                "; pinning cap: only position rules discriminate and \
                 they would be half or more of the rule set after \
                 {n_added} added rule(s)"
            );
            break;
        }
        // Score each candidate by counting with it added (the
        // density probe; node budget alone bounds it).
        let mut best: Option<Rule> = None;
        let mut best_key: Option<((i64, usize), i64, u64)> = None;
        for (rank, cand) in &shortlist {
            let mut trial = rules.clone();
            trial.push(cand.clone());
            let outcome = count_solutions(
                &trial,
                width,
                height,
                check_alphabet,
                colors,
                SCORE_CAP,
                SCORE_NODE_BUDGET,
                DEFAULT_TIME_BUDGET_S,
                Some(ideal),
            );
            total_nodes += outcome.nodes;
            total_seconds += outcome.seconds;
            // An exact count ranks ahead of a probe count of
            // the same value; among probes, fewer solutions
            // found = stronger cut.
            let key = (
                if outcome.exhausted {
                    (0, outcome.count)
                } else {
                    (1, outcome.count)
                },
                *rank,
                outcome.nodes,
            );
            if best_key.is_none_or(|b| key < b) {
                best_key = Some(key);
                best = Some(cand.clone());
                if outcome.exhausted && outcome.count <= 1 {
                    break; // cannot do better than unique
                }
            }
        }
        let Some(best) = best else {
            report.detail += &format!(
                "; no discriminator candidate could be scored after \
                 {n_added} added rule(s)"
            );
            break;
        };
        rules.push(best);
        n_added += 1;
    }
    if report.unique {
        // Pinning proof: does the task stay unique with every
        // position rule removed?
        let global_rules: Vec<Rule> = rules
            .iter()
            .filter(|r| r.kind != "position")
            .cloned()
            .collect();
        if !global_rules.is_empty() && global_rules.len() < rules.len() {
            match check_uniqueness(
                &global_rules,
                ideal,
                width,
                height,
                check_alphabet,
                colors,
                2,
                node_budget,
                time_budget_s,
            ) {
                Ok(sub) => {
                    report.global_only_unique = sub.unique;
                    total_nodes += sub.nodes;
                    total_seconds += sub.seconds;
                    report.nodes = total_nodes;
                    report.seconds = total_seconds;
                }
                Err(_) => {
                    report.global_only_unique = false;
                }
            }
        } else if global_rules.is_empty() {
            report.global_only_unique = false;
        } else {
            // No position rules at all: pinning is global by
            // construction.
            report.global_only_unique = true;
        }
    }
    Ok((rules, report))
}

/// [`enforce_uniqueness`] with Python's defaults (shape_kind
/// "", max additions [`MAX_DISCRIMINATORS`], default budgets,
/// loop time budget 30s).
pub fn enforce_uniqueness_default(
    rules: &[Rule],
    ideal: &Drawing,
    width: usize,
    height: usize,
    alphabet: &[String],
    colors: &[String],
) -> Result<(Vec<Rule>, UniquenessReport), String> {
    enforce_uniqueness(
        rules,
        ideal,
        width,
        height,
        alphabet,
        colors,
        "",
        MAX_DISCRIMINATORS,
        DEFAULT_NODE_BUDGET,
        DEFAULT_TIME_BUDGET_S,
        30.0,
    )
}

// ---------------------------------------------------------------------------
// Difficulty floor: minimum task strength, measured
// ---------------------------------------------------------------------------

/// Every one-cell neighbour of the task's ideal drawing:
/// recolour one filled cell, re-symbol one filled cell (in
/// unconstrained mode also to a fresh novel symbol), empty
/// one filled cell, fill one empty cell. Each mutant differs
/// from the ideal in exactly one cell, in Python's order.
pub fn one_cell_mutants(task: &Task) -> Vec<Drawing> {
    let ideal = &task.ideal;
    let (width, height) = (ideal.width, ideal.height);
    let colors = &task.allowed_colors;
    // Unconstrained mode: a one-cell neighbour may also hold a
    // novel symbol outside the palette (the prompt/scorer allow
    // any symbol), so the floor must test that neighbour too.
    let mut symbols_owned: Vec<String> = task.allowed_symbols.clone();
    if task.symbol_mode == "unconstrained" {
        symbols_owned.push(fresh_novel_symbol(&task.allowed_symbols, &task.rules));
    }
    let symbols = &symbols_owned;
    let spec: BTreeMap<(usize, usize), (String, String)> = ideal
        .filled_cells()
        .iter()
        .map(|b| ((b.x, b.y), (b.color.clone(), b.symbol.clone())))
        .collect();
    let build = |changed: &BTreeMap<(usize, usize), (String, String)>| -> Drawing {
        Drawing::from_cells(
            width,
            height,
            changed
                .iter()
                .map(|(&(x, y), (c, s))| Block::new(x, y, c.clone(), s.clone()))
                .collect::<Vec<_>>(),
        )
    };
    if colors.is_empty() || symbols.is_empty() || width == 0 || height == 0 {
        return Vec::new();
    }
    let mut mutants: Vec<Drawing> = Vec::new();
    for (pos, (color, symbol)) in &spec {
        for alt_color in colors {
            if alt_color != color {
                let mut changed = spec.clone();
                changed.insert(*pos, (alt_color.clone(), symbol.clone()));
                mutants.push(build(&changed));
            }
        }
        for alt_symbol in symbols {
            if alt_symbol != symbol {
                let mut changed = spec.clone();
                changed.insert(*pos, (color.clone(), alt_symbol.clone()));
                mutants.push(build(&changed));
            }
        }
        let mut changed = spec.clone();
        changed.remove(pos);
        mutants.push(build(&changed));
    }
    for y in 0..height {
        for x in 0..width {
            if !spec.contains_key(&(x, y)) {
                let mut changed = spec.clone();
                changed.insert((x, y), (colors[0].clone(), symbols[0].clone()));
                mutants.push(build(&changed));
            }
        }
    }
    mutants
}

/// The measured difficulty floor: at least [`MIN_RULES`]
/// rules, at least [`MIN_FILLED_CELLS`] filled cells, and NO
/// one-cell neighbour of the ideal is a correct solution
/// (binary verdict 1.0). Returns (ok, reason,
/// n_mutants_checked, failing_mutant).
pub fn difficulty_floor_ok(task: &Task) -> (bool, String, usize, Option<Drawing>) {
    if task.rules.len() < MIN_RULES {
        return (
            false,
            format!("only {} rule(s), floor is {MIN_RULES}", task.rules.len()),
            0,
            None,
        );
    }
    if task.ideal.n_filled() < MIN_FILLED_CELLS {
        return (
            false,
            format!(
                "only {} filled cell(s), floor is {MIN_FILLED_CELLS}",
                task.ideal.n_filled()
            ),
            0,
            None,
        );
    }
    let mutants = one_cell_mutants(task);
    let n_mutants = mutants.len();
    for mutant in mutants {
        let result = engine_verify::verify::verify_drawing(task, &mutant);
        if result.verdict >= 1.0 {
            let reason = format!(
                "one-cell mutant solves the task (verdict 1.0): {}",
                engine_core::py_repr_str_list(&mutant.rows_as_text())
            );
            return (false, reason, n_mutants, Some(mutant));
        }
    }
    (true, "floor met".to_string(), n_mutants, None)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn strings(v: &[&str]) -> Vec<String> {
        v.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn count_solutions_caps_and_exhausts() {
        // 2x1, exactly one red and exactly one '*' cell: the
        // red* block sits in either cell, the other empty.
        let rules = vec![
            Rule::from_pairs(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "1"),
                    ("op", "=="),
                ],
            ),
            Rule::from_pairs(
                "count",
                &[
                    ("target", "symbol"),
                    ("value", "*"),
                    ("n", "1"),
                    ("op", "=="),
                ],
            ),
        ];
        let alphabet = strings(&["*"]);
        let colors = strings(&["red", "blue"]);
        let capped = count_solutions(&rules, 2, 1, &alphabet, &colors, 2, 100000, 10.0, None);
        assert_eq!(capped.count, 2);
        assert!(!capped.exhausted); // cap hit = lower bound
        let exact = count_solutions(&rules, 2, 1, &alphabet, &colors, 10, 100000, 10.0, None);
        assert_eq!(exact.count, 2);
        assert!(exact.exhausted);
        // Node budget binds: 1 node cannot exhaust.
        let starved = count_solutions(&rules, 2, 1, &alphabet, &colors, 10, 1, 10.0, None);
        assert!(!starved.exhausted);
    }

    #[test]
    fn count_solutions_huge_pyramid_is_degenerate_not_panic() {
        // Regression (next9 safety): rows=100000 passes
        // validate_rule_params (canonical ints, shape=pyramid)
        // but the pyramid is above the engine cell bound.
        // This used to panic through the pyramid_cells
        // wrapper, breaking the degenerate-never-panic
        // contract; it must be count 0, not exhausted.
        let rules = vec![Rule::from_pairs(
            "construction",
            &[
                ("shape", "pyramid"),
                ("apex_x", "0"),
                ("apex_y", "0"),
                ("rows", "100000"),
            ],
        )];
        let out = count_solutions(
            &rules,
            3,
            3,
            &strings(&["*"]),
            &strings(&["red"]),
            2,
            100_000,
            10.0,
            None,
        );
        assert_eq!(out.count, 0);
        assert!(!out.exhausted);
        assert!(out.solutions.is_empty());
    }

    #[test]
    fn count_solutions_huge_exclusion_rect_is_clamped() {
        // Regression (next9 safety fuzz): an exclusion rect
        // far larger than the grid used to materialise every
        // rect cell (OOM). Clamped to the grid, every cell is
        // excluded, so exactly the empty drawing satisfies it.
        let rules = vec![Rule::from_pairs(
            "exclusion",
            &[("x0", "0"), ("y0", "0"), ("x1", "100000"), ("y1", "100000")],
        )];
        let out = count_solutions(
            &rules,
            2,
            2,
            &strings(&["*"]),
            &strings(&["red"]),
            2,
            100_000,
            10.0,
            None,
        );
        assert_eq!(out.count, 1);
        assert!(out.exhausted);
    }

    #[test]
    fn count_solutions_setup_bounds_are_typed_refusals() {
        // Regression (next15 safety): setup (symmetry classes,
        // per-class domains, six neighbour lists per cell,
        // quadratic palette/rule scans) runs before the first
        // search node, so the node budget never priced it:
        // 1024x1024 at node_budget=1 cost ~26s of setup, a
        // 50_000-symbol alphabet on 2x2 ~11.6s. Above the
        // declared MAX_COUNT_* bounds the answer is a typed
        // refusal (count 0, not exhausted, reason named),
        // decided before setup; in-bound behaviour is the
        // fingerprint-verified unchanged path.
        let alpha = strings(&["*"]);
        let colors = strings(&["red"]);
        // Oversize grid: refused even at node_budget=1.
        let out = count_solutions(
            &[],
            MAX_COUNT_CELLS + 1,
            1,
            &alpha,
            &colors,
            2,
            1,
            10.0,
            None,
        );
        assert_eq!(out.count, 0);
        assert!(!out.exhausted);
        assert!(out.solutions.is_empty());
        assert!(out.refusal.as_deref().is_some_and(|r| r.contains("cells")));
        // Oversize alphabet (pairs bound), small grid.
        let big_alpha: Vec<String> = (0..=MAX_COUNT_ALPHABET_PAIRS)
            .map(|i| format!("s{i}"))
            .collect();
        let out = count_solutions(&[], 2, 2, &big_alpha, &colors, 2, 100_000, 10.0, None);
        assert_eq!(out.count, 0);
        assert!(!out.exhausted);
        assert!(out.refusal.as_deref().is_some_and(|r| r.contains("pairs")));
        // Oversize rule list.
        let many_rules: Vec<Rule> = (0..=MAX_COUNT_RULES)
            .map(|_| {
                Rule::from_pairs(
                    "count",
                    &[
                        ("target", "color"),
                        ("value", "red"),
                        ("n", "1"),
                        ("op", "=="),
                    ],
                )
            })
            .collect();
        let out = count_solutions(&many_rules, 2, 2, &alpha, &colors, 2, 100_000, 10.0, None);
        assert_eq!(out.count, 0);
        assert!(!out.exhausted);
        assert!(out.refusal.as_deref().is_some_and(|r| r.contains("rules")));
        // Oversize rule-parameter bytes (one huge values list).
        let huge_values = "red,".repeat(MAX_COUNT_RULE_PARAM_BYTES / 4 + 1);
        let huge_rule = vec![Rule::from_pairs(
            "equal_division",
            &[
                ("target", "color"),
                ("values", huge_values.as_str()),
                ("each", "1"),
            ],
        )];
        let out = count_solutions(&huge_rule, 2, 2, &alpha, &colors, 2, 100_000, 10.0, None);
        assert_eq!(out.count, 0);
        assert!(!out.exhausted);
        assert!(out.refusal.as_deref().is_some_and(|r| r.contains("bytes")));
        // Stored-solution bound: huge cap with a huge budget
        // on a 2x2 grid could store unbounded drawings.
        let out = count_solutions(&[], 2, 2, &alpha, &colors, usize::MAX, u64::MAX, 10.0, None);
        assert_eq!(out.count, 0);
        assert!(!out.exhausted);
        assert!(out.refusal.as_deref().is_some_and(|r| r.contains("cap")));
        // The internal density-probe shape (cap 1e9, node
        // budget 800, small grid) is NOT refused: at most one
        // solution per node bounds storage.
        let out = count_solutions(
            &[],
            2,
            2,
            &alpha,
            &colors,
            SCORE_CAP,
            SCORE_NODE_BUDGET,
            10.0,
            None,
        );
        assert!(out.refusal.is_none());
        assert_eq!(out.count, 16);
        assert!(out.exhausted);
        // Ordinary in-bound count carries no refusal.
        let out = count_solutions(&[], 3, 3, &alpha, &colors, 2, 100_000, 10.0, None);
        assert!(out.refusal.is_none());
        assert_eq!(out.count, 2);
    }

    #[test]
    fn check_uniqueness_exhaustive_and_freedom() {
        let alphabet = strings(&["*"]);
        let colors = strings(&["red", "blue"]);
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
        let report = check_uniqueness_default(&rules, &ideal, 2, 1, &alphabet, &colors).unwrap();
        assert!(report.unique);
        assert_eq!(report.method, "exhaustive");
        assert!(is_confirmed_fields(report.unique, &report.method));

        // Freedom collapse: only the symbol is mentioned, the
        // colour can swap red -> blue freely.
        let colors3 = strings(&["red", "blue", "green"]);
        let rules2 = vec![Rule::from_pairs(
            "count",
            &[
                ("target", "symbol"),
                ("value", "*"),
                ("n", "1"),
                ("op", "=="),
            ],
        )];
        let ideal2 = Drawing::from_cells(1, 1, [Block::new(0, 0, "red", "*")]);
        let report2 =
            check_uniqueness_default(&rules2, &ideal2, 1, 1, &alphabet, &colors3).unwrap();
        assert!(!report2.unique);
        assert_eq!(report2.method, "not-unique");
        let second = report2.second_solution.unwrap();
        assert_eq!(second.at(0, 0).unwrap().color, "blue");

        // Ideal violating its own rules is an error, not a verdict.
        let bad = Drawing::from_cells(2, 1, [Block::new(1, 0, "red", "*")]);
        assert!(check_uniqueness_default(&rules, &bad, 2, 1, &alphabet, &colors).is_err());
    }

    #[test]
    fn discriminator_and_pinning() {
        let alphabet = strings(&["*", "#"]);
        let colors = strings(&["red", "blue"]);
        let ideal = Drawing::from_cells(2, 1, [Block::new(0, 0, "red", "*")]);
        let other = Drawing::empty(2, 1);
        let disc = find_discriminator(&ideal, &other, &[], 2, 1, &alphabet, &colors, "")
            .expect("a discriminator exists");
        assert!(rule_holds(&disc, &ideal));
        assert!(!rule_holds(&disc, &other));
        // Position is last resort: a count discriminates here.
        assert_eq!(disc.kind, "count");
        let all = find_discriminators(&ideal, &other, &[], 2, 1, &alphabet, &colors, "");
        assert_eq!(all[0], disc);
        assert!(all
            .iter()
            .all(|r| rule_holds(r, &ideal) && !rule_holds(r, &other)));

        let pos = Rule::from_pairs(
            "position",
            &[("x", "0"), ("y", "0"), ("color", "red"), ("symbol", "*")],
        );
        let cnt = Rule::from_pairs(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "1"),
                ("op", "=="),
            ],
        );
        assert_eq!(position_rule_fraction(&[]), 0.0);
        assert_eq!(position_rule_fraction(&[pos.clone(), cnt.clone()]), 0.5);
        assert!(!position_add_allowed(&[pos.clone(), cnt.clone()]));
        assert!(position_add_allowed(&[cnt.clone(), cnt]));
        assert!(!is_confirmed_fields(true, "unproven"));
        assert!(is_confirmed_fields(true, "propagation"));
        assert!(!is_confirmed_fields(false, "exhaustive"));
    }

    #[test]
    fn enforce_and_floor() {
        // Loose 3x3: two red* cells; the loop must either prove
        // unique (then re-check agrees) or label non-unique --
        // never claim unique falsely. Position fraction < 0.5.
        let alphabet = strings(&["*", "#"]);
        let colors = strings(&["red", "blue"]);
        let ideal = Drawing::from_cells(
            3,
            3,
            [Block::new(0, 0, "red", "*"), Block::new(2, 2, "red", "*")],
        );
        let rules = vec![Rule::from_pairs(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "2"),
                ("op", "=="),
            ],
        )];
        let (final_rules, report) =
            enforce_uniqueness_default(&rules, &ideal, 3, 3, &alphabet, &colors).unwrap();
        assert!(report.position_rule_fraction < 0.5);
        if report.unique {
            let recheck =
                check_uniqueness_default(&final_rules, &ideal, 3, 3, &alphabet, &colors).unwrap();
            assert!(recheck.unique);
        }

        // Difficulty floor: unique 2x1 task above has < 3 filled
        // cells, so the floor fails on cell count.
        let task = Task::new(
            "T-test",
            1,
            2,
            1,
            "line",
            "constrained",
            alphabet.clone(),
            colors.clone(),
            vec![
                Rule::from_pairs(
                    "position",
                    &[("x", "0"), ("y", "0"), ("color", "red"), ("symbol", "*")],
                ),
                Rule::from_pairs(
                    "exclusion",
                    &[("x0", "1"), ("y0", "0"), ("x1", "1"), ("y1", "0")],
                ),
            ],
            Drawing::from_cells(2, 1, [Block::new(0, 0, "red", "*")]),
        );
        let (ok, reason, n, mutant) = difficulty_floor_ok(&task);
        assert!(!ok);
        assert!(reason.contains("filled cell"));
        assert_eq!(n, 0);
        assert!(mutant.is_none());
        // Mutants: recolour(1) + re-symbol(1) + remove(1) +
        // fill empty(1) = 4.
        assert_eq!(one_cell_mutants(&task).len(), 4);
    }

    #[test]
    fn expanded_domain_refutes_novel_symbol_swap() {
        // The 2026-12-18 adversarial witness in miniature: rules
        // pin the colour and the filled count but never mention
        // the symbol, so over the palette {D} the drawing looks
        // unique while a novel symbol (any symbol may be used)
        // is a second solution.
        let alphabet = strings(&["D"]);
        let colors = strings(&["red", "blue"]);
        let ideal = Drawing::from_cells(
            2,
            1,
            [Block::new(0, 0, "red", "D"), Block::new(1, 0, "red", "D")],
        );
        let rules = vec![
            Rule::from_pairs(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "2"),
                    ("op", "=="),
                ],
            ),
            Rule::from_pairs(
                "count",
                &[
                    ("target", "color"),
                    ("value", "blue"),
                    ("n", "0"),
                    ("op", "=="),
                ],
            ),
        ];
        let palette_only =
            check_uniqueness_default(&rules, &ideal, 2, 1, &alphabet, &colors).unwrap();
        assert!(palette_only.unique, "{}", palette_only.detail);
        let expanded = check_uniqueness_expanded(
            &rules,
            &ideal,
            2,
            1,
            &alphabet,
            &colors,
            2,
            DEFAULT_NODE_BUDGET,
            DEFAULT_TIME_BUDGET_S,
        )
        .unwrap();
        assert!(!expanded.unique);
        assert_eq!(expanded.method, "not-unique");
        let second = expanded.second_solution.expect("second solution");
        assert_ne!(second, ideal);
        assert!(
            second
                .filled_cells()
                .iter()
                .any(|b| !alphabet.contains(&b.symbol)),
            "second solution must use a novel symbol: {:?}",
            second.rows_as_text()
        );

        // The expanded loop repairs it by pinning the palette
        // symbol (never by mentioning the representative), and
        // the repaired claim survives a fresh representative.
        let (final_rules, report) = enforce_uniqueness_expanded(
            &rules,
            &ideal,
            2,
            1,
            &alphabet,
            &colors,
            "",
            MAX_DISCRIMINATORS,
            DEFAULT_NODE_BUDGET,
            DEFAULT_TIME_BUDGET_S,
            30.0,
        )
        .unwrap();
        assert!(report.unique, "{}", report.detail);
        assert!(report.detail.contains("expanded"));
        let representative = fresh_novel_symbol(&alphabet, &rules);
        assert!(
            !final_rules
                .iter()
                .any(|r| rule_mentions_symbol(r, &representative)),
            "no issued rule may mention the representative"
        );
        let recheck = check_uniqueness_expanded(
            &final_rules,
            &ideal,
            2,
            1,
            &alphabet,
            &colors,
            2,
            DEFAULT_NODE_BUDGET,
            DEFAULT_TIME_BUDGET_S,
        )
        .unwrap();
        assert!(recheck.unique, "{}", recheck.detail);
        // A second, different novel symbol is also excluded:
        // count over palette + both novel symbols directly.
        let mut wider = alphabet.clone();
        wider.push("\u{00a7}".to_string());
        wider.push("\u{00b6}".to_string());
        let wider_check =
            check_uniqueness_default(&final_rules, &ideal, 2, 1, &wider, &colors).unwrap();
        assert!(wider_check.unique, "{}", wider_check.detail);
    }

    #[test]
    fn fresh_novel_symbol_skips_palette_and_mentions() {
        let alphabet = strings(&["\u{00a7}", "*"]);
        let rules = vec![Rule::from_pairs(
            "count",
            &[
                ("target", "symbol"),
                ("value", "\u{00b6}"),
                ("n", "0"),
                ("op", "=="),
            ],
        )];
        assert_eq!(fresh_novel_symbol(&alphabet, &rules), "\u{2020}");
        let expanded = expanded_alphabet(&alphabet, &rules);
        assert_eq!(
            expanded,
            strings(&["\u{00a7}", "*", "\u{00b6}", "\u{2020}"])
        );
        assert!(rule_mentions_symbol(&rules[0], "\u{00b6}"));
        assert!(!rule_mentions_symbol(&rules[0], "\u{2020}"));
    }

    #[test]
    fn adversarial_certificate_hard_gate() {
        let alphabet = vec!["*".to_string()];
        let colors = vec!["red".to_string()];
        let count_star = vec![Rule::from_pairs(
            "count",
            &[
                ("target", "symbol"),
                ("value", "*"),
                ("n", "1"),
                ("op", "=="),
            ],
        )];
        // Ideal outside the palette was certified exhaustive before.
        let off = Drawing::from_cells(1, 1, [Block::new(0, 0, "blue", "*")]);
        assert!(check_uniqueness_default(&count_star, &off, 1, 1, &alphabet, &colors).is_err());
        // Dimension mismatch was certified before.
        let pin = vec![Rule::from_pairs(
            "position",
            &[("x", "0"), ("y", "0"), ("color", "red"), ("symbol", "*")],
        )];
        let big = Drawing::from_cells(2, 2, [Block::new(0, 0, "red", "*")]);
        assert!(check_uniqueness_default(&pin, &big, 1, 1, &alphabet, &colors).is_err());
        // Empty rules / empty ideal / cap < 2: clean Err.
        let ideal = Drawing::from_cells(1, 1, [Block::new(0, 0, "red", "*")]);
        assert!(check_uniqueness_default(&[], &ideal, 1, 1, &alphabet, &colors).is_err());
        assert!(
            check_uniqueness_default(&pin, &Drawing::empty(1, 1), 1, 1, &alphabet, &colors)
                .is_err()
        );
        assert!(check_uniqueness(&pin, &ideal, 1, 1, &alphabet, &colors, 1, 1000, 1.0).is_err());
        // Duplicate palette: no panic (freedom witness unwrapped).
        let dup_colors = vec!["red".to_string(), "red".to_string()];
        let report =
            check_uniqueness_default(&count_star, &ideal, 1, 1, &alphabet, &dup_colors).unwrap();
        assert!(report.unique);
        // Degenerate counter: 0, not exhausted, no panic.
        let outcome = count_solutions_default(&[], 0, 3, &alphabet, &colors);
        assert_eq!(outcome.count, 0);
        assert!(!outcome.exhausted);
        let outcome = count_solutions_default(&count_star, 2, 2, &[], &[]);
        assert_eq!(outcome.count, 0);
        assert!(!outcome.exhausted);
        // Fresh symbol with every candidate taken: no panic.
        let taken: Vec<String> = NOVEL_SYMBOL_CANDIDATES
            .iter()
            .map(|s| s.to_string())
            .collect();
        let fresh = fresh_novel_symbol(&taken, &[]);
        assert!(!taken.contains(&fresh));
    }

    #[test]
    fn enumeration_feasible_huge_grid_is_false_not_overflow() {
        assert!(!enumeration_feasible(&[], usize::MAX, 2));
        assert!(!enumeration_feasible(&[], usize::MAX, usize::MAX));
        assert!(enumeration_feasible(&[], 5, 5));
        assert!(!enumeration_feasible(&[], 100, 100));
    }
}
