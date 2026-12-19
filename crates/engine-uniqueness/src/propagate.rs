//! Deterministic forced propagation: uniqueness by construction.
//! Faithful port of `engine/propagate.py`.
//!
//! Proves a rule set admits exactly one drawing -- without
//! enumerating the cell space -- by deterministic fixpoint
//! iteration over per-cell domains. Domains start full
//! (`{EMPTY} union colors x symbols`); each rule kind gets a SOUND
//! contracting propagator (it may only remove a value no satisfying
//! drawing can hold at that cell); propagators iterate to a
//! fixpoint or a contradiction. If the fixpoint assigns every cell,
//! the reconstruction is the unique satisfying drawing. The ordered
//! forced-step trace is the certificate; step strings match Python
//! byte for byte.
//!
//! Coverage: position, exclusion, construction, symmetry, tiling
//! (weak arc consistency -- never forces a cell filled), count,
//! equal_division, adjacency_ban, adjacency_require. NOT
//! propagated: percentage, mixed (documented incompleteness, safe
//! by construction). Singleton-consistency probing runs on grids
//! of at most [`PROBE_MAX_CELLS`] cells, bounded by
//! [`PROBE_BUDGET`] probe fixpoints.
//!
//! Python domains are arbitrary-precision int bitmasks; here a
//! mask is a `Vec<u64>` so any alphabet size works (e.g. 8 colours
//! x 26 letters + EMPTY = 209 tokens). Token order is Python's:
//! EMPTY first (bit 0), then every (colour, symbol) pair, colours
//! outer.

use engine_core::blocks::{Block, Drawing};
use engine_core::program::Rule;
use engine_rules::rules::{cells_in_direction, check_rules, pyramid_cells};

/// Probing runs only on grids up to this many cells.
pub const PROBE_MAX_CELLS: usize = 25;

/// Maximum probe fixpoints per `propagate` call. Exhausting it
/// means "stalled", never a guess.
pub const PROBE_BUDGET: usize = 4000;

/// Result of [`propagate`] / [`prove_unique`]: status is "proven",
/// "stalled", or "contradiction" (a domain emptied -- on a valid
/// task a propagator bug, reported, never hidden). `assignment` is
/// the reconstructed drawing when proven. `steps` is the ordered
/// forced-step trace; `cells_forced` counts singleton domains.
#[derive(Clone, Debug, PartialEq)]
pub struct PropagationResult {
    /// Status tag.
    pub status: String,
    /// Cell assignment.
    pub assignment: Option<Drawing>,
    /// Steps.
    pub steps: Vec<String>,
    /// Steps.
    pub n_steps: usize,
    /// Cells forced by propagation.
    pub cells_forced: usize,
    /// Total cells.
    pub cells_total: usize,
}

impl PropagationResult {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let steps: Vec<String> = self
            .steps
            .iter()
            .map(|s| engine_core::json_str(s))
            .collect();
        let assignment = match &self.assignment {
            Some(d) => d.to_json(),
            None => "null".to_string(),
        };
        format!(
            "{{\"status\": {}, \"assignment\": {}, \"steps\": [{}], \
             \"n_steps\": {}, \"cells_forced\": {}, \"cells_total\": {}}}",
            engine_core::json_str(&self.status),
            assignment,
            steps.join(", "),
            self.n_steps,
            self.cells_forced,
            self.cells_total
        )
    }
}

// ---------------------------------------------------------------------------
// Domain masks (Vec<u64>; Python int bitmask semantics)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct Mask(Vec<u64>);

impl Mask {
    fn zero(words: usize) -> Mask {
        Mask(vec![0; words])
    }

    fn full(n_tokens: usize) -> Mask {
        let words = n_tokens.div_ceil(64);
        let mut mask = Mask(vec![u64::MAX; words]);
        let excess = words * 64 - n_tokens;
        if excess > 0 {
            mask.0[words - 1] = u64::MAX >> excess;
        }
        mask
    }

    fn bit(i: usize, words: usize) -> Mask {
        let mut mask = Mask::zero(words);
        mask.0[i / 64] = 1u64 << (i % 64);
        mask
    }

    fn and(&self, other: &Mask) -> Mask {
        Mask(
            self.0
                .iter()
                .zip(other.0.iter())
                .map(|(a, b)| a & b)
                .collect(),
        )
    }

    fn or(&self, other: &Mask) -> Mask {
        Mask(
            self.0
                .iter()
                .zip(other.0.iter())
                .map(|(a, b)| a | b)
                .collect(),
        )
    }

    /// `self & ~other` (within the token universe).
    fn and_not(&self, other: &Mask) -> Mask {
        Mask(
            self.0
                .iter()
                .zip(other.0.iter())
                .map(|(a, b)| a & !b)
                .collect(),
        )
    }

    fn is_empty(&self) -> bool {
        self.0.iter().all(|w| *w == 0)
    }

    fn intersects(&self, other: &Mask) -> bool {
        self.0.iter().zip(other.0.iter()).any(|(a, b)| a & b != 0)
    }

    fn popcount(&self) -> usize {
        self.0.iter().map(|w| w.count_ones() as usize).sum()
    }

    /// Bit positions set, lowest first (Python `_iter_bits`).
    fn iter_bits(&self) -> Vec<usize> {
        let mut out = Vec::new();
        for (wi, word) in self.0.iter().enumerate() {
            let mut w = *word;
            while w != 0 {
                // `w & -w`: isolate lowest set bit (MSRV 1.87
                // has no `isolate_lowest_one`, stable since 1.97).
                let lowest = w & w.wrapping_neg();
                out.push(wi * 64 + lowest.trailing_zeros() as usize);
                w ^= lowest;
            }
        }
        out
    }
}

// The message is diagnostic provenance for the contradiction;
// PropagationResult carries only the status label.
#[allow(dead_code)]
struct Contradiction(String);

// ---------------------------------------------------------------------------
// Compiled rules
// ---------------------------------------------------------------------------

#[derive(Clone)]
enum Compiled {
    Position {
        idx: usize,
        bit: Mask,
        label: String,
    },
    Exclusion {
        cells: Vec<usize>,
        label: String,
    },
    Construction {
        cells: Vec<usize>,
        label: String,
    },
    Symmetry {
        pairs: Vec<(usize, usize)>,
        label: String,
    },
    Tiling {
        pairs: Vec<(usize, usize)>,
        label: String,
    },
    Count {
        mask: Mask,
        n: i64,
        op: String,
        label: String,
    },
    EqualDivision {
        masks: Vec<Mask>,
        each: i64,
        total: i64,
        // False when listed values repeat: unlisted filled cells
        // are then required by the checker semantics, not removed.
        remove_unlisted: bool,
        label: String,
    },
    Adjacency {
        ban: bool,
        first_mask: Mask,
        second_mask: Mask,
        neighbours: Vec<Vec<usize>>,
        label: String,
    },
    Nop,
    /// A rule no drawing in the domain can satisfy (position
    /// outside the grid or outside the passed alphabets, pyramid
    /// cell outside the grid, unknown construction shape).
    /// Adversarial fuzz (independent.rs) found these panicking
    /// (overflow / token lookup) instead of contradicting; valid
    /// generated tasks never contain them, so the ruler for issued
    /// tasks is unchanged.
    Unsatisfiable {
        label: String,
    },
}

struct Propagator {
    width: usize,
    height: usize,
    n_cells: usize,
    tokens: Vec<Option<(String, String)>>,
    words: usize,
    full_mask: Mask,
    filled_mask: Mask,
    empty_bit: Mask,
    domains: Vec<Mask>,
    steps: Vec<String>,
    collect_steps: bool,
    compiled: Vec<Compiled>,
}

impl Propagator {
    fn new(
        rules: &[Rule],
        width: usize,
        height: usize,
        colors: &[String],
        symbols: &[String],
    ) -> Propagator {
        let mut tokens: Vec<Option<(String, String)>> = vec![None];
        for color in colors {
            for symbol in symbols {
                tokens.push(Some((color.clone(), symbol.clone())));
            }
        }
        let words = tokens.len().div_ceil(64);
        let full_mask = Mask::full(tokens.len());
        let empty_bit = Mask::bit(0, words);
        let filled_mask = full_mask.and_not(&empty_bit);
        let n_cells = width * height;
        let mut prop = Propagator {
            width,
            height,
            n_cells,
            tokens,
            words,
            full_mask: full_mask.clone(),
            filled_mask,
            empty_bit,
            domains: vec![full_mask; n_cells],
            steps: Vec::new(),
            collect_steps: true,
            compiled: Vec::new(),
        };
        prop.compiled = rules.iter().map(|r| prop.compile(r)).collect();
        prop
    }

    fn idx(&self, x: i64, y: i64) -> usize {
        (y as usize) * self.width + x as usize
    }

    fn xy(&self, idx: usize) -> (usize, usize) {
        (idx % self.width, idx / self.width)
    }

    fn token_name(&self, token: &Option<(String, String)>) -> String {
        match token {
            None => "empty".to_string(),
            Some((c, s)) => format!("{c}={s}"),
        }
    }

    fn token_bit(&self, token: &Option<(String, String)>) -> Mask {
        let pos = self
            .tokens
            .iter()
            .position(|t| t == token)
            .unwrap_or_else(|| panic!("token {token:?} not in the passed alphabets"));
        Mask::bit(pos, self.words)
    }

    /// Intersect a domain with `new_mask`. Contradiction on an
    /// empty domain. True iff the domain changed (logs one
    /// certificate step).
    fn restrict(
        &mut self,
        idx: usize,
        new_mask: &Mask,
        reason: &str,
    ) -> Result<bool, Contradiction> {
        let old = self.domains[idx].clone();
        let new = old.and(new_mask);
        if new.is_empty() {
            let (x, y) = self.xy(idx);
            return Err(Contradiction(format!(
                "cell ({x}, {y}) emptied by {reason}"
            )));
        }
        if new == old {
            return Ok(false);
        }
        let count = new.popcount();
        self.domains[idx] = new;
        if self.collect_steps {
            let (x, y) = self.xy(idx);
            self.steps.push(format!(
                "{reason}: cell ({x},{y}) restricted to {count} value(s)"
            ));
        }
        Ok(true)
    }

    fn remove(&mut self, idx: usize, mask: &Mask, reason: &str) -> Result<bool, Contradiction> {
        let keep = self.full_mask.and_not(mask);
        self.restrict(idx, &keep, reason)
    }

    fn side_mask(&self, side: &str) -> Mask {
        let (kind, value) = match side.split_once(':') {
            Some((k, v)) => (k, v),
            None => (side, ""),
        };
        let mut mask = Mask::zero(self.words);
        for (i, token) in self.tokens.iter().enumerate() {
            if let Some((c, s)) = token {
                let pick = if kind == "color" { c } else { s };
                if pick == value {
                    mask = mask.or(&Mask::bit(i, self.words));
                }
            }
        }
        mask
    }

    fn target_mask(&self, target: &str, value: &str) -> Mask {
        let mut mask = Mask::zero(self.words);
        for (i, token) in self.tokens.iter().enumerate() {
            if let Some((c, s)) = token {
                let pick = if target == "color" { c } else { s };
                if pick == value {
                    mask = mask.or(&Mask::bit(i, self.words));
                }
            }
        }
        mask
    }

    fn compile(&self, rule: &Rule) -> Compiled {
        let int = |key: &str| -> i64 {
            rule.get(key).parse::<i64>().unwrap_or_else(|_| {
                panic!(
                    "invalid literal for int() with base 10: {}",
                    engine_core::py_repr_str(rule.get(key))
                )
            })
        };
        match rule.kind.as_str() {
            "position" => {
                let (x, y) = (int("x"), int("y"));
                let token = Some((
                    rule.get("color").to_string(),
                    rule.get("symbol").to_string(),
                ));
                if x < 0
                    || y < 0
                    || x >= self.width as i64
                    || y >= self.height as i64
                    || !self.tokens.contains(&token)
                {
                    return Compiled::Unsatisfiable {
                        label: format!(
                            "position ({},{})={}:{} is outside the grid or alphabets",
                            rule.get("x"),
                            rule.get("y"),
                            rule.get("color"),
                            rule.get("symbol")
                        ),
                    };
                }
                let idx = self.idx(x, y);
                let bit = self.token_bit(&token);
                Compiled::Position {
                    idx,
                    bit,
                    label: format!(
                        "position ({},{})={}:{}",
                        rule.get("x"),
                        rule.get("y"),
                        rule.get("color"),
                        rule.get("symbol")
                    ),
                }
            }
            "exclusion" => {
                let mut cells = Vec::new();
                for y in int("y0")..=int("y1") {
                    for x in int("x0")..=int("x1") {
                        if x >= 0 && x < self.width as i64 && y >= 0 && y < self.height as i64 {
                            cells.push(self.idx(x, y));
                        }
                    }
                }
                Compiled::Exclusion {
                    cells,
                    label: format!(
                        "exclusion ({},{})-({},{})",
                        rule.get("x0"),
                        rule.get("y0"),
                        rule.get("x1"),
                        rule.get("y1")
                    ),
                }
            }
            "construction" => {
                let pyramid = pyramid_cells(int("apex_x"), int("apex_y"), int("rows"));
                if rule.get("shape") != "pyramid"
                    || pyramid.iter().any(|(x, y)| {
                        *x < 0 || *x >= self.width as i64 || *y < 0 || *y >= self.height as i64
                    })
                {
                    return Compiled::Unsatisfiable {
                        label: format!(
                            "construction {} apex=({},{}) rows={} cannot be filled in the grid",
                            rule.get("shape"),
                            rule.get("apex_x"),
                            rule.get("apex_y"),
                            rule.get("rows")
                        ),
                    };
                }
                let cells = pyramid.into_iter().map(|(x, y)| self.idx(x, y)).collect();
                Compiled::Construction {
                    cells,
                    label: format!(
                        "construction pyramid apex=({},{}) rows={}",
                        rule.get("apex_x"),
                        rule.get("apex_y"),
                        rule.get("rows")
                    ),
                }
            }
            "symmetry" => {
                let axis = rule.get("axis");
                let axes: Vec<&str> = if axis == "both" {
                    vec!["vertical", "horizontal"]
                } else {
                    vec![axis]
                };
                let mut pairs = Vec::new();
                let mut seen: Vec<(usize, usize)> = Vec::new();
                for y in 0..self.height as i64 {
                    for x in 0..self.width as i64 {
                        for ax in &axes {
                            let mx = if *ax == "vertical" {
                                self.width as i64 - 1 - x
                            } else {
                                x
                            };
                            let my = if *ax == "horizontal" {
                                self.height as i64 - 1 - y
                            } else {
                                y
                            };
                            let (a, b) = (self.idx(x, y), self.idx(mx, my));
                            if a != b && !seen.contains(&(b, a)) {
                                pairs.push((a, b));
                                seen.push((a, b));
                            }
                        }
                    }
                }
                Compiled::Symmetry {
                    pairs,
                    label: format!("symmetry {axis}"),
                }
            }
            "tiling" => {
                let (px, py) = (int("period_x"), int("period_y"));
                let mut pairs = Vec::new();
                let mut seen: Vec<(usize, usize)> = Vec::new();
                for y in 0..self.height as i64 {
                    for x in 0..self.width as i64 {
                        for (ox, oy) in [(px, 0), (0, py), (px, py)] {
                            let (nx, ny) = (x + ox, y + oy);
                            if nx >= 0
                                && nx < self.width as i64
                                && ny >= 0
                                && ny < self.height as i64
                            {
                                let (a, b) = (self.idx(x, y), self.idx(nx, ny));
                                if !seen.contains(&(a, b)) {
                                    pairs.push((a, b));
                                    seen.push((a, b));
                                }
                            }
                        }
                    }
                }
                Compiled::Tiling {
                    pairs,
                    label: format!("tiling period=({px},{py})"),
                }
            }
            "count" => Compiled::Count {
                mask: self.target_mask(rule.get("target"), rule.get("value")),
                n: int("n"),
                op: rule.get("op").to_string(),
                label: format!(
                    "count {}={} {} {}",
                    rule.get("target"),
                    rule.get("value"),
                    rule.get("op"),
                    rule.get("n")
                ),
            },
            "equal_division" => {
                let target = rule.get("target");
                let values: Vec<&str> = rule.get("values").split(',').collect();
                let each = int("each");
                let masks = values.iter().map(|v| self.target_mask(target, v)).collect();
                let mut distinct = values.clone();
                distinct.sort();
                distinct.dedup();
                Compiled::EqualDivision {
                    masks,
                    each,
                    total: values.len() as i64 * each,
                    remove_unlisted: distinct.len() == values.len(),
                    label: format!(
                        "equal_division {target} {} each={each}",
                        engine_core::py_repr_str_list(
                            &values.iter().map(|v| v.to_string()).collect::<Vec<_>>()
                        )
                    ),
                }
            }
            "adjacency_ban" | "adjacency_require" => {
                let first_mask = self.side_mask(rule.get("first"));
                let second_mask = self.side_mask(rule.get("second"));
                let direction = rule.get("direction");
                let radius = int("radius");
                let mut neighbours = Vec::new();
                for y in 0..self.height as i64 {
                    for x in 0..self.width as i64 {
                        let cells = cells_in_direction(
                            self.width as i64,
                            self.height as i64,
                            x,
                            y,
                            radius,
                            direction,
                        )
                        .unwrap_or_else(|e| panic!("{e}"));
                        neighbours
                            .push(cells.into_iter().map(|(nx, ny)| self.idx(nx, ny)).collect());
                    }
                }
                Compiled::Adjacency {
                    ban: rule.kind == "adjacency_ban",
                    first_mask,
                    second_mask,
                    neighbours,
                    label: format!(
                        "{} {} -> {} {direction} r{radius}",
                        rule.kind,
                        rule.get("first"),
                        rule.get("second")
                    ),
                }
            }
            "percentage" | "mixed" => Compiled::Nop,
            other => panic!(
                "no propagator for rule kind {}",
                engine_core::py_repr_str(other)
            ),
        }
    }
}

impl Propagator {
    /// Exact count bounds over must/can cells. Shared by count and
    /// equal_division. Port of Python `_prop_count`.
    fn prop_count(
        &mut self,
        match_mask: &Mask,
        n: i64,
        op: &str,
        label: &str,
    ) -> Result<bool, Contradiction> {
        let mut changed = false;
        let mut must = 0i64;
        let mut can = 0i64;
        let mut can_cells: Vec<usize> = Vec::new();
        for (idx, dom) in self.domains.iter().enumerate() {
            if dom.and_not(match_mask).is_empty() && dom.intersects(match_mask) {
                must += 1;
                can += 1;
                can_cells.push(idx);
            } else if dom.intersects(match_mask) {
                can += 1;
                can_cells.push(idx);
            }
        }
        match op {
            "==" => {
                if must > n || can < n {
                    return Err(Contradiction(format!("{label}: must={must} can={can}")));
                }
                if can == n {
                    for idx in &can_cells {
                        changed |= self.restrict(*idx, match_mask, label)?;
                    }
                }
                if must == n {
                    for idx in 0..self.domains.len() {
                        let dom = self.domains[idx].clone();
                        if dom.intersects(match_mask)
                            && !(dom.and_not(match_mask).is_empty() && dom.intersects(match_mask))
                        {
                            changed |= self.remove(idx, match_mask, label)?;
                        }
                    }
                }
            }
            ">=" => {
                if can < n {
                    return Err(Contradiction(format!("{label}: can={can} < {n}")));
                }
                if can == n {
                    for idx in &can_cells {
                        changed |= self.restrict(*idx, match_mask, label)?;
                    }
                }
            }
            "<=" => {
                if must > n {
                    return Err(Contradiction(format!("{label}: must={must} > {n}")));
                }
                if must == n {
                    for idx in 0..self.domains.len() {
                        let dom = self.domains[idx].clone();
                        if dom.intersects(match_mask)
                            && !(dom.and_not(match_mask).is_empty() && dom.intersects(match_mask))
                        {
                            changed |= self.remove(idx, match_mask, label)?;
                        }
                    }
                }
            }
            other => panic!("unknown comparison op {}", engine_core::py_repr_str(other)),
        }
        Ok(changed)
    }

    /// Exact total-filled bounds (equal_division).
    fn prop_total_filled(&mut self, total: i64, label: &str) -> Result<bool, Contradiction> {
        let mut changed = false;
        let mut must_filled = 0i64;
        let mut can_filled = 0i64;
        for dom in &self.domains {
            if !dom.intersects(&self.empty_bit) {
                must_filled += 1;
                can_filled += 1;
            } else if dom.intersects(&self.filled_mask) {
                can_filled += 1;
            }
        }
        if must_filled > total || can_filled < total {
            return Err(Contradiction(format!(
                "{label}: filled must={must_filled} can={can_filled} \
                 total={total}"
            )));
        }
        if can_filled == total {
            for idx in 0..self.domains.len() {
                let dom = self.domains[idx].clone();
                if dom.intersects(&self.empty_bit) && dom.intersects(&self.filled_mask) {
                    let empty = self.empty_bit.clone();
                    changed |= self.remove(idx, &empty, label)?;
                }
            }
        }
        if must_filled == total {
            for idx in 0..self.domains.len() {
                let dom = self.domains[idx].clone();
                if dom.intersects(&self.empty_bit) && dom.intersects(&self.filled_mask) {
                    let empty = self.empty_bit.clone();
                    changed |= self.restrict(idx, &empty, label)?;
                }
            }
        }
        Ok(changed)
    }

    fn prop_one(&mut self, entry: &Compiled) -> Result<bool, Contradiction> {
        match entry {
            Compiled::Position { idx, bit, label } => self.restrict(*idx, bit, label),
            Compiled::Exclusion { cells, label } => {
                let mut changed = false;
                for idx in cells {
                    let empty = self.empty_bit.clone();
                    changed |= self.restrict(*idx, &empty, label)?;
                }
                Ok(changed)
            }
            Compiled::Construction { cells, label } => {
                let mut changed = false;
                for idx in cells {
                    let empty = self.empty_bit.clone();
                    changed |= self.remove(*idx, &empty, label)?;
                }
                Ok(changed)
            }
            Compiled::Symmetry { pairs, label } => {
                let mut changed = false;
                for (a, b) in pairs {
                    let inter = self.domains[*a].and(&self.domains[*b]);
                    if inter.is_empty() {
                        let (ax, ay) = self.xy(*a);
                        let (bx, by) = self.xy(*b);
                        return Err(Contradiction(format!(
                            "{label}: mirror cells ({ax}, {ay}) / ({bx}, \
                             {by}) share no value"
                        )));
                    }
                    changed |= self.restrict(*a, &inter, label)?;
                    changed |= self.restrict(*b, &inter, label)?;
                }
                Ok(changed)
            }
            Compiled::Tiling { pairs, label } => {
                let mut changed = false;
                for (a, b) in pairs {
                    // Weak arc consistency: a filled token v at one
                    // end is supported only if the other end can
                    // hold v or be empty. EMPTY always supported.
                    for (src, dst) in [(*a, *b), (*b, *a)] {
                        let dom_src = self.domains[src].clone();
                        let dom_dst = self.domains[dst].clone();
                        let mut bad = Mask::zero(self.words);
                        for bit_pos in dom_src.and(&self.filled_mask).iter_bits() {
                            let bit = Mask::bit(bit_pos, self.words);
                            if !dom_dst.intersects(&bit) && !dom_dst.intersects(&self.empty_bit) {
                                bad = bad.or(&bit);
                            }
                        }
                        if !bad.is_empty() {
                            changed |= self.remove(src, &bad, label)?;
                        }
                    }
                }
                Ok(changed)
            }
            Compiled::Count { mask, n, op, label } => self.prop_count(mask, *n, op, label),
            Compiled::EqualDivision {
                masks,
                each,
                total,
                remove_unlisted,
                label,
            } => {
                let mut changed = false;
                let mut listed = Mask::zero(self.words);
                for mask in masks {
                    listed = listed.or(mask);
                }
                let unlisted_filled = self.filled_mask.and_not(&listed);
                if *remove_unlisted && !unlisted_filled.is_empty() {
                    for idx in 0..self.n_cells {
                        if self.domains[idx].intersects(&unlisted_filled) {
                            changed |= self.remove(idx, &unlisted_filled, label)?;
                        }
                    }
                }
                for mask in masks {
                    changed |= self.prop_count(mask, *each, "==", label)?;
                }
                changed |= self.prop_total_filled(*total, label)?;
                Ok(changed)
            }
            Compiled::Adjacency {
                ban,
                first_mask,
                second_mask,
                neighbours,
                label,
            } => {
                let mut changed = false;
                for idx in 0..self.domains.len() {
                    // Python fetches dom when the loop reaches idx
                    // (later cells see earlier removals); mutations
                    // during this cell's processing do not refresh
                    // the local dom.
                    let dom = self.domains[idx].clone();
                    let must_first =
                        dom.and_not(first_mask).is_empty() && dom.intersects(first_mask);
                    if *ban {
                        if must_first {
                            for nb in &neighbours[idx] {
                                if self.domains[*nb].intersects(second_mask) {
                                    changed |= self.remove(*nb, second_mask, label)?;
                                }
                            }
                        }
                        let mut bad_first = Mask::zero(self.words);
                        for bit_pos in dom.and(first_mask).iter_bits() {
                            let bit = Mask::bit(bit_pos, self.words);
                            for nb in &neighbours[idx] {
                                let ndom = &self.domains[*nb];
                                if ndom.and_not(second_mask).is_empty()
                                    && ndom.intersects(second_mask)
                                {
                                    bad_first = bad_first.or(&bit);
                                    break;
                                }
                            }
                        }
                        if !bad_first.is_empty() {
                            changed |= self.remove(idx, &bad_first, label)?;
                        }
                    } else {
                        let can_second: Vec<usize> = neighbours[idx]
                            .iter()
                            .copied()
                            .filter(|nb| self.domains[*nb].intersects(second_mask))
                            .collect();
                        if dom.intersects(first_mask) && can_second.is_empty() {
                            changed |= self.remove(idx, first_mask, label)?;
                        } else if must_first && can_second.len() == 1 {
                            let nb = can_second[0];
                            changed |= self.restrict(nb, second_mask, label)?;
                        }
                    }
                }
                Ok(changed)
            }
            Compiled::Nop => Ok(false),
            Compiled::Unsatisfiable { label } => Err(Contradiction(label.clone())),
        }
    }

    /// Iterate all propagators until no domain changes. Returns
    /// "proven" (all singleton) or "stalled".
    fn fixpoint(&mut self) -> Result<&'static str, Contradiction> {
        loop {
            let mut changed = false;
            for i in 0..self.compiled.len() {
                let entry = self.compiled[i].clone();
                changed |= self.prop_one(&entry)?;
            }
            if !changed {
                break;
            }
        }
        if self.domains.iter().all(|d| d.popcount() == 1) {
            Ok("proven")
        } else {
            Ok("stalled")
        }
    }

    fn reconstruction(&self) -> Drawing {
        let mut blocks = Vec::new();
        for (idx, dom) in self.domains.iter().enumerate() {
            if *dom == self.empty_bit {
                continue;
            }
            let bits = dom.iter_bits();
            assert_eq!(bits.len(), 1);
            let token = self.tokens[bits[0]]
                .clone()
                .expect("non-empty singleton is a filled token");
            let (x, y) = self.xy(idx);
            blocks.push(Block::new(x, y, token.0, token.1));
        }
        Drawing::from_cells(self.width, self.height, blocks)
    }

    fn cells_forced(&self) -> usize {
        self.domains.iter().filter(|d| d.popcount() == 1).count()
    }
}

fn result_from(prop: &Propagator, status: &str) -> PropagationResult {
    PropagationResult {
        status: status.to_string(),
        assignment: if status == "proven" {
            Some(prop.reconstruction())
        } else {
            None
        },
        steps: prop.steps.clone(),
        n_steps: prop.steps.len(),
        cells_forced: prop.cells_forced(),
        cells_total: prop.n_cells,
    }
}

/// Deterministic fixpoint propagation over per-cell domains.
/// Status "proven" / "stalled" / "contradiction" (see module
/// docs). `probe=false` skips singleton-consistency probing.
/// Panics on non-positive size or empty alphabets (Python raises
/// `ValueError`).
pub fn propagate(
    rules: &[Rule],
    width: usize,
    height: usize,
    colors: &[String],
    symbols: &[String],
    probe: bool,
) -> PropagationResult {
    if width == 0 || height == 0 {
        panic!("grid size must be positive, got {width}x{height}");
    }
    if colors.is_empty() || symbols.is_empty() {
        panic!("colours and symbols must be non-empty");
    }
    let mut prop = Propagator::new(rules, width, height, colors, symbols);
    let status = match prop.fixpoint() {
        Ok(status) => status,
        Err(_) => return result_from(&prop, "contradiction"),
    };
    if status == "proven" {
        return result_from(&prop, "proven");
    }
    if probe && prop.n_cells <= PROBE_MAX_CELLS {
        // A contradiction reached by probing means no satisfying
        // drawing exists: report it. (Python raised here; the
        // adversarial fuzz criterion is no panic on rule sets
        // within the documented vocabulary. Valid tasks, whose
        // ideal satisfies every rule, never reach this.)
        return match probe_fixpoint(&mut prop) {
            Ok(status) => result_from(&prop, status),
            Err(_) => result_from(&prop, "contradiction"),
        };
    }
    result_from(&prop, "stalled")
}

/// Singleton-consistency probing on a stalled small grid. Port of
/// Python `_probe`: only refutations are kept, never assignments.
fn probe_fixpoint(prop: &mut Propagator) -> Result<&'static str, Contradiction> {
    let mut probes = 0usize;
    loop {
        if prop.domains.iter().all(|d| d.popcount() == 1) {
            return Ok("proven");
        }
        let mut removed_any = false;
        // Most-constrained cells first: fewest values, then row-major.
        let mut order: Vec<usize> = prop
            .domains
            .iter()
            .enumerate()
            .filter(|(_, d)| d.popcount() > 1)
            .map(|(i, _)| i)
            .collect();
        order.sort_by_key(|i| (prop.domains[*i].popcount(), *i));
        for idx in order {
            if probes >= PROBE_BUDGET {
                return Ok("stalled");
            }
            if prop.domains[idx].popcount() <= 1 {
                continue;
            }
            for bit_pos in prop.domains[idx].clone().iter_bits() {
                if probes >= PROBE_BUDGET {
                    return Ok("stalled");
                }
                if prop.domains[idx].popcount() <= 1 {
                    break;
                }
                let bit = Mask::bit(bit_pos, prop.words);
                if !prop.domains[idx].intersects(&bit) {
                    continue;
                }
                probes += 1;
                let mut trial = prop.domains.clone();
                trial[idx] = bit.clone();
                // Silent fixpoint on a scratch copy.
                let saved_domains = std::mem::replace(&mut prop.domains, trial);
                let saved_steps = std::mem::take(&mut prop.steps);
                let saved_collect = prop.collect_steps;
                prop.collect_steps = false;
                let outcome = prop.fixpoint();
                prop.domains = saved_domains;
                prop.steps = saved_steps;
                prop.collect_steps = saved_collect;
                if outcome.is_err() {
                    let token = prop.tokens[bit_pos].clone();
                    let (x, y) = prop.xy(idx);
                    let reason = format!(
                        "probe: cell ({x},{y}) cannot be {}",
                        prop.token_name(&token)
                    );
                    prop.remove(idx, &bit, &reason)?;
                    removed_any = true;
                    let status = prop.fixpoint()?;
                    if status == "proven" {
                        return Ok("proven");
                    }
                    break;
                }
            }
            if removed_any {
                break;
            }
        }
        if !removed_any {
            return Ok("stalled");
        }
    }
}

/// Prove a rule set admits exactly one drawing (the ideal) by
/// propagation. Status "proven" ONLY if the fixpoint assigns every
/// cell AND the reconstruction satisfies ALL rules AND equals the
/// ideal; otherwise "stalled" or "contradiction".
pub fn prove_unique(
    rules: &[Rule],
    ideal: &Drawing,
    width: usize,
    height: usize,
    colors: &[String],
    symbols: &[String],
    probe: bool,
) -> PropagationResult {
    let result = propagate(rules, width, height, colors, symbols, probe);
    if result.status != "proven" {
        return result;
    }
    let assignment = result
        .assignment
        .clone()
        .expect("proven result carries an assignment");
    let bad = check_rules(rules, &assignment).iter().any(|r| !r.satisfied);
    if bad || assignment != *ideal {
        return PropagationResult {
            status: "stalled".to_string(),
            assignment: None,
            steps: result.steps,
            n_steps: result.n_steps,
            cells_forced: result.cells_forced,
            cells_total: result.cells_total,
        };
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use engine_core::program::Rule;

    fn alphabets() -> (Vec<String>, Vec<String>) {
        (
            vec!["red".into(), "blue".into()],
            vec!["*".into(), "#".into()],
        )
    }

    #[test]
    fn position_and_exclusion_prove() {
        let (colors, symbols) = alphabets();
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
        let result = prove_unique(&rules, &ideal, 2, 1, &colors, &symbols, true);
        assert_eq!(result.status, "proven");
        assert_eq!(result.assignment.unwrap(), ideal);
        assert_eq!(result.cells_forced, 2);
        assert_eq!(result.n_steps, result.steps.len());
        assert!(result.steps[0].starts_with("position (0,0)=red:*"));
    }

    #[test]
    fn stalled_and_contradiction() {
        let (colors, symbols) = alphabets();
        // Percentage is not propagated: stalls, never guesses.
        let rules = vec![Rule::from_pairs(
            "percentage",
            &[
                ("target", "color"),
                ("value", "red"),
                ("p", "50"),
                ("op", "=="),
            ],
        )];
        let result = propagate(&rules, 2, 2, &colors, &symbols, false);
        assert_eq!(result.status, "stalled");
        assert_eq!(result.cells_forced, 0);
        // Contradictory positions on one cell via count 0 + position.
        let rules = vec![
            Rule::from_pairs(
                "position",
                &[("x", "0"), ("y", "0"), ("color", "red"), ("symbol", "*")],
            ),
            Rule::from_pairs(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "0"),
                    ("op", "=="),
                ],
            ),
            Rule::from_pairs(
                "exclusion",
                &[("x0", "1"), ("y0", "0"), ("x1", "1"), ("y1", "0")],
            ),
        ];
        let result = propagate(&rules, 2, 1, &colors, &symbols, true);
        assert_eq!(result.status, "contradiction");
    }

    #[test]
    fn symmetry_count_proves_and_wrong_ideal_stalls() {
        let (colors, symbols) = alphabets();
        // 3x1: symmetry + exactly 2 red + position centre empty via
        // exclusion -> both ends red; symbol forced by count of *.
        let rules = vec![
            Rule::from_pairs("symmetry", &[("axis", "vertical")]),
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
                    ("target", "symbol"),
                    ("value", "*"),
                    ("n", "2"),
                    ("op", "=="),
                ],
            ),
            Rule::from_pairs(
                "exclusion",
                &[("x0", "1"), ("y0", "0"), ("x1", "1"), ("y1", "0")],
            ),
        ];
        let ideal = Drawing::from_cells(
            3,
            1,
            [Block::new(0, 0, "red", "*"), Block::new(2, 0, "red", "*")],
        );
        let result = prove_unique(&rules, &ideal, 3, 1, &colors, &symbols, true);
        assert_eq!(result.status, "proven", "{:?}", result.steps);
        // Same rules, wrong ideal: not proven (stalled), not hidden.
        let wrong = Drawing::from_cells(
            3,
            1,
            [Block::new(0, 0, "blue", "#"), Block::new(2, 0, "blue", "#")],
        );
        let result = prove_unique(&rules, &wrong, 3, 1, &colors, &symbols, true);
        assert_eq!(result.status, "stalled");
        assert!(result.assignment.is_none());
    }
}
