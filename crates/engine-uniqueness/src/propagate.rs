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
//! by construction).
//!
//! Completeness scope, declared (2026-12-23): propagation
//! completeness is claimed ONLY for definite-Horn / forced-cell
//! encodings (every clause at most one positive literal), where
//! forced cells are exactly the derived cells and the derivation
//! is the certificate (`lean/PropagatorCompleteness.lean`).
//! Outside Horn propagation is sound but incomplete -- a unique
//! solution can exist with nothing derivable -- and this general
//! propagator likewise stalls on some unique tasks
//! (`lean/Propagation.lean` R1). "Stalled" never means "not
//! unique". See [`declare_clause_encoding_scope`].
//! Singleton-consistency probing runs on grids
//! of at most [`PROBE_MAX_CELLS`] cells, bounded by
//! [`PROBE_BUDGET`] probe fixpoints.
//!
//! Python domains are arbitrary-precision int bitmasks; here a
//! mask is a `Vec<u64>` so any alphabet size works (e.g. 8 colours
//! x 26 letters + EMPTY = 209 tokens). Token order is Python's:
//! EMPTY first (bit 0), then every (colour, symbol) pair, colours
//! outer.

use engine_core::blocks::{is_valid_token, Block, Drawing};
use engine_core::program::Rule;
use engine_rules::rules::{
    cells_in_direction, try_check_rule, try_pyramid_cells, validate_rule_params,
};

/// Probing runs only on grids up to this many cells.
pub const PROBE_MAX_CELLS: usize = 25;

/// Largest grid [`propagate`] will set up domains for
/// (1024x1024; the house grid cap in the text families is
/// 1,000,000 cells and issued drawing tasks are far smaller).
/// The previous admission (16,777,216 cells, no other bound)
/// let a 4096x4096 grid with one no-op rule cost ~4s / ~900MiB
/// of domain setup, and alphabet/rule/parameter sizes were
/// unbounded (2026-12-24 audit, mirroring the `count_solutions`
/// setup bounds). Above any `MAX_PROPAGATE_*` bound the result
/// is a typed refusal: status "stalled", `refusal = Some(..)`,
/// no assignment -- unproven, never a verdict, decided before
/// any setup work.
pub const MAX_PROPAGATE_CELLS: usize = 1_048_576;
/// Largest alphabet pair count (`colors.len() * symbols.len()`)
/// [`propagate`] accepts (issued tasks use at most 8x8=64; the
/// house gate pair bound, as in `count_solutions`). Setup dedup
/// is quadratic in each alphabet and every token is cloned per
/// pair: a 50,000-symbol alphabet on a 2x2 grid cost ~10s
/// before the first propagation step (2026-12-24 audit).
pub const MAX_PROPAGATE_ALPHABET_PAIRS: usize = 4096;
/// Largest rule count [`propagate`] accepts. Private-constraint
/// certification legitimately carries up to ~2 rules per cell
/// (exclusion cover + position pins) on a 1,000,000-cell grid,
/// so this sits above that; the per-kind work estimate below
/// prices what each rule actually materialises.
pub const MAX_PROPAGATE_RULES: usize = 4_194_304;
/// Largest total rule kind + parameter bytes [`propagate`]
/// accepts (private rules on a 1,000,000-cell grid carry
/// ~30MB; one forged `equal_division` values list must not
/// dwarf that). Kind bytes count too: they were unpriced, and
/// the validator's error label repr-escapes a forged kind at
/// up to 4x its length per rule (2026-12-24 audit: twenty
/// 1MB control-char kinds cost ~7s of validation alone).
pub const MAX_PROPAGATE_RULE_PARAM_BYTES: usize = 67_108_864;
/// Largest kind + parameter bytes in any single rule. Bounds
/// the validator error label and the compiled label one rule
/// can materialise (an `equal_division` values list of a
/// million short values still fits); the total bound above
/// prices the sum.
pub const MAX_PROPAGATE_RULE_BYTES: usize = 4_194_304;
/// Largest domain-mask word count (`cells * ceil((pairs+1)/64)`)
/// [`propagate`] accepts: domains are one mask allocation per
/// cell, so cells and palette size multiply (1,000,000 cells x
/// a 64x64 palette cost ~1.3s / ~530MiB of setup alone).
pub const MAX_PROPAGATE_DOMAIN_WORDS: u128 = 16_777_216;
/// Deterministic work budget for one [`propagate`] call, in
/// estimated units: the preflight setup estimate (dedup, token
/// cloning, domains, per-kind compiled structures, alphabet
/// bytes cloned into a proven assignment) plus a per-rule scan
/// charge on every fixpoint round and probing trial and a
/// per-restriction charge for the certificate step string
/// (its label is cloned into every step: a 10KB count value
/// on a 100x100 grid produced 100MB of steps from a 10KB
/// input before the label was priced, 2026-12-24 audit).
/// There is no node budget here to price any of this --
/// 2,000 adjacency rules on a 64x64 grid cost ~22s / ~820MiB
/// of compiled neighbour lists, and 20,000 count rules on a
/// 100x100 grid ~8s of fixpoint scanning (2026-12-24 audit).
/// The budget is a function of the inputs alone (never wall
/// time), sits ~4x above the largest legitimate shape
/// (1,000,000 cells, ~500,000 private rules), and exhausting
/// it is the same typed refusal as an over-bound setup:
/// "stalled", never a verdict. In-bound inputs run the
/// unchanged algorithm and produce identical results.
pub const MAX_PROPAGATE_WORK: u128 = 268_435_456;

/// Maximum probe fixpoints per `propagate` call. Exhausting it
/// means "stalled", never a guess.
pub const PROBE_BUDGET: usize = 4000;

/// Longest rule kind that can be registered (the longest,
/// `adjacency_require`, is 17 bytes); longer kinds compile to
/// unsatisfiable without echoing the forged text.
const MAX_RULE_KIND_BYTES: usize = 64;

/// Length of `text` after JSON string escaping (the form steps
/// and assignment blocks take in [`PropagationResult::to_json`]).
/// A control character is a valid alphabet token and escapes to
/// six bytes; charging the raw length priced a 10KB control
/// colour on a 50x50 grid at 25MB of blocks while its JSON was
/// 150MB and took ~8s of per-character escaping (next18 audit).
/// Plain tokens escape to themselves, so legit charges are
/// unchanged.
fn json_escaped_len(text: &str) -> u128 {
    text.chars()
        .map(|c| match c {
            '"' | '\\' | '\n' | '\r' | '\t' => 2,
            c if (c as u32) < 0x20 => 6,
            c => c.len_utf8() as u128,
        })
        .sum()
}

/// True when a rule is certainly invalid AND validating it
/// would materialise a huge error label: the validator
/// repr-escapes the offending parameter (up to 4x, formatted
/// per character), so sixteen hand-built count rules with a
/// 4MB control-char value cost ~28s of validation in setup
/// estimate + compile, charged only their parameter bytes
/// (next18 audit). Every condition here is a subset of the
/// validator's own rejections -- no registered kind needs
/// more than five parameters or a key over 32 bytes, integer/
/// enum parameters are at most 20 bytes when valid, and no
/// valid parameter value is empty or carries whitespace, a
/// control character, `|` or `;` -- so short-circuiting to a
/// bounded unsatisfiable label never accepts or reinterprets
/// a rule; it only skips building the echo.
/// Plain-token forbidden characters (whitespace, control,
/// `|`, `;`), byte-fast for the ASCII case: a huge valid token
/// is scanned here in estimate and compile, and a per-character
/// Unicode class check cost ~8ns/char (next18 audit). Any
/// non-ASCII byte falls back to the exact character check.
fn has_plain_token_forbidden(v: &str) -> bool {
    if v.bytes().any(|b| b >= 0x80) {
        v.chars()
            .any(|c| c.is_whitespace() || c.is_control() || c == '|' || c == ';')
    } else {
        v.bytes()
            .any(|b| b <= b' ' || b == 0x7f || b == b'|' || b == b';')
    }
}

fn certainly_invalid(rule: &Rule) -> bool {
    // Any plain-token-forbidden character in the kind, a key, or
    // a value, at ANY length: valid kinds/keys are plain ASCII
    // and try_rule_params rejects such values outright, so this
    // stays a subset of the validator's rejections. The next18
    // >1024-only gate left two repr-echo holes (next19 audit):
    // 60,000 count rules with a 1024-byte control-char target
    // took 18.0s / 583MB of per-character repr formatting and
    // label storage, and 900,000 unknown-kind rules with a
    // 64-byte control-char kind took 8.6s / 473MB, both with
    // refusal=false; the x-char controls took 1.1s / 1.3s.
    if has_plain_token_forbidden(&rule.kind)
        || rule.params.len() > 8
        || rule
            .params
            .iter()
            .any(|(k, _)| k.len() > 32 || has_plain_token_forbidden(k))
    {
        return true;
    }
    let token_keys: &[&str] = match rule.kind.as_str() {
        "count" | "percentage" => &["value"],
        "mixed" => &["value1", "value2"],
        "equal_division" => &["values"],
        "position" => &["color", "symbol"],
        "adjacency_ban" | "adjacency_require" => &["first", "second"],
        _ => &[],
    };
    rule.params.iter().any(|(k, v)| {
        v.is_empty()
            || has_plain_token_forbidden(v)
            || (v.len() > 1024 && !token_keys.contains(&k.as_str()))
    })
}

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
    /// Typed refusal reason when the input was rejected
    /// before setup (above a declared `MAX_PROPAGATE_*`
    /// bound) or the deterministic work budget ran out:
    /// status is "stalled" and there is no assignment, so a
    /// refusal can never read as a verdict. `None` when
    /// propagation actually ran to a fixpoint (proven,
    /// stalled, or contradiction on the merits).
    pub refusal: Option<String>,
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
        // The refusal key appears only when present, so the
        // JSON of every in-bound result is byte-identical to
        // the Python-shaped original.
        let refusal = match &self.refusal {
            Some(reason) => format!(", \"refusal\": {}", engine_core::json_str(reason)),
            None => String::new(),
        };
        format!(
            "{{\"status\": {}, \"assignment\": {}, \"steps\": [{}], \
             \"n_steps\": {}, \"cells_forced\": {}, \"cells_total\": {}{}}}",
            engine_core::json_str(&self.status),
            assignment,
            steps.join(", "),
            self.n_steps,
            self.cells_forced,
            self.cells_total,
            refusal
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
    /// Deterministic work units charged so far (setup estimate
    /// seed + fixpoint/probe scan charges).
    work: u128,
    /// Set when the work budget ran out; the result is then a
    /// typed refusal, not a contradiction.
    refusal: Option<String>,
}

impl Propagator {
    fn new(
        rules: &[Rule],
        width: usize,
        height: usize,
        colors: &[String],
        symbols: &[String],
        setup_work: u128,
    ) -> Propagator {
        // Alphabets are sets: duplicate entries must not create
        // duplicate tokens (distinct bits, same drawing value).
        let mut uniq_colors: Vec<&String> = Vec::new();
        for c in colors {
            if !uniq_colors.contains(&c) {
                uniq_colors.push(c);
            }
        }
        let mut uniq_symbols: Vec<&String> = Vec::new();
        for s in symbols {
            if !uniq_symbols.contains(&s) {
                uniq_symbols.push(s);
            }
        }
        let mut tokens: Vec<Option<(String, String)>> = vec![None];
        for color in uniq_colors {
            for symbol in uniq_symbols.iter() {
                tokens.push(Some((color.clone(), (*symbol).clone())));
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
            work: setup_work,
            refusal: None,
        };
        prop.compiled = rules.iter().map(|r| prop.compile(r)).collect();
        prop
    }

    /// Charge deterministic work units; false (and a typed
    /// refusal recorded) once the budget is exhausted.
    fn charge(&mut self, units: u128) -> bool {
        self.work = self.work.saturating_add(units);
        if self.work > MAX_PROPAGATE_WORK && self.refusal.is_none() {
            self.refusal = Some(format!(
                "propagation work budget of {MAX_PROPAGATE_WORK} units exhausted; \
                 setup and fixpoint scanning are not otherwise priced"
            ));
        }
        self.refusal.is_none()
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
        match self.tokens.iter().position(|t| t == token) {
            Some(pos) => Mask::bit(pos, self.words),
            None => Mask::zero(self.words),
        }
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
        // Each restriction allocates a mask and (usually) a
        // certificate step string embedding the rule label;
        // charge the label's JSON-escaped bytes plus the step
        // suffix so total step volume (raw and serialised) is
        // bounded by the same budget. Exhaustion
        // aborts here, before the step is pushed: one rule
        // restricting many cells must not allocate its whole
        // step volume before the next scan charge notices.
        if !self.charge(self.words as u128 + 48 + json_escaped_len(reason)) {
            return Err(Contradiction("work budget exhausted".to_string()));
        }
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
        // A forged megabyte kind must not reach the validator,
        // whose error label repr-escapes it at up to 4x length;
        // every registered kind is far below this bound.
        if rule.kind.len() > MAX_RULE_KIND_BYTES {
            return Compiled::Unsatisfiable {
                label: "rule kind exceeds the registered-kind length bound".to_string(),
            };
        }
        // Corrupt/hand-built rules (unknown kind/target/op/axis/
        // direction/radius/shape, bad or missing integers) are
        // unsatisfiable, never reinterpreted and never a panic:
        // previously e.g. axis="diagonal" compiled as horizontal
        // and propagate() could return "proven".
        if certainly_invalid(rule) {
            return Compiled::Unsatisfiable {
                label: "rule parameters are not plain tokens".to_string(),
            };
        }
        if let Err(e) = validate_rule_params(rule) {
            return Compiled::Unsatisfiable { label: e };
        }
        let int = |key: &str| -> i64 { rule.get(key).parse::<i64>().unwrap_or(0) };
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
                // Clamp to the grid: a corrupt huge rectangle must
                // not iterate out-of-grid cells.
                let mut cells = Vec::new();
                for y in int("y0").max(0)..=int("y1").min(self.height as i64 - 1) {
                    for x in int("x0").max(0)..=int("x1").min(self.width as i64 - 1) {
                        cells.push(self.idx(x, y));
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
                let (apex_x, apex_y, rows) = (int("apex_x"), int("apex_y"), int("rows"));
                let fits = rows > 0
                    && apex_y >= 0
                    && apex_y.saturating_add(rows - 1) < self.height as i64
                    && apex_x.saturating_sub(rows - 1) >= 0
                    && apex_x.saturating_add(rows - 1) < self.width as i64;
                // Checked twin: `propagate` gates
                // width*height <= MAX_PROPAGATE_CELLS and a
                // fitting pyramid has rows <= height and
                // rows <= width, so rows^2 <= width*height
                // and this cannot error today. If it ever
                // did, Unsatisfiable (the corrupt-rule
                // refusal above) is fail-safe: it can never
                // certify uniqueness.
                let pyramid = if fits {
                    match try_pyramid_cells(apex_x, apex_y, rows) {
                        Ok(cells) => cells,
                        Err(e) => return Compiled::Unsatisfiable { label: e },
                    }
                } else {
                    Vec::new()
                };
                if rule.get("shape") != "pyramid" || !fits {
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
                            // Mirror is an involution and cells are
                            // visited in idx order, so each unordered
                            // pair is first met as (min, max): a < b
                            // emits the same pairs in the same order
                            // as the old seen-Vec scan, in O(cells).
                            if a < b {
                                pairs.push((a, b));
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
                // Duplicate (a, b) pairs are impossible unless a
                // period is 0: a fixes the source cell, and the three
                // offsets (px,0), (0,py), (px,py) are pairwise distinct
                // iff px != 0 and py != 0. Only the degenerate case
                // needs a seen-set; the common case is a plain push.
                let mut seen: std::collections::HashSet<(usize, usize)> =
                    std::collections::HashSet::new();
                let dedup = px == 0 || py == 0;
                for y in 0..self.height as i64 {
                    for x in 0..self.width as i64 {
                        for (ox, oy) in [(px, 0), (0, py), (px, py)] {
                            let Some((nx, ny)) = x.checked_add(ox).zip(y.checked_add(oy)) else {
                                continue;
                            };
                            if nx >= 0
                                && nx < self.width as i64
                                && ny >= 0
                                && ny < self.height as i64
                            {
                                let (a, b) = (self.idx(x, y), self.idx(nx, ny));
                                if !dedup || seen.insert((a, b)) {
                                    pairs.push((a, b));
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
                    total: (values.len() as i128 * each as i128)
                        .clamp(i64::MIN as i128, i64::MAX as i128)
                        as i64,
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
                        .unwrap_or_default();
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
            other => Compiled::Unsatisfiable {
                label: format!(
                    "no propagator for rule kind {}",
                    engine_core::py_repr_str(other)
                ),
            },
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
            other => {
                return Err(Contradiction(format!(
                    "unknown comparison op {}",
                    engine_core::py_repr_str(other)
                )))
            }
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
                for (idx, cell_neighbours) in neighbours.iter().enumerate() {
                    // Python fetches dom when the loop reaches idx
                    // (later cells see earlier removals); mutations
                    // during this cell's processing do not refresh
                    // the local dom.
                    let dom = self.domains[idx].clone();
                    let must_first =
                        dom.and_not(first_mask).is_empty() && dom.intersects(first_mask);
                    if *ban {
                        if must_first {
                            for nb in cell_neighbours {
                                if self.domains[*nb].intersects(second_mask) {
                                    changed |= self.remove(*nb, second_mask, label)?;
                                }
                            }
                        }
                        let mut bad_first = Mask::zero(self.words);
                        for bit_pos in dom.and(first_mask).iter_bits() {
                            let bit = Mask::bit(bit_pos, self.words);
                            for nb in cell_neighbours {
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
                        let can_second: Vec<usize> = cell_neighbours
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

    /// Estimated scan cost of one `prop_one` call, charged
    /// before it runs so a single rule cannot overshoot the
    /// budget by more than its own (already charged) scan.
    fn scan_cost(&self, entry: &Compiled) -> u128 {
        let cells = self.n_cells as u128;
        let words = self.words as u128;
        let tokens = self.tokens.len() as u128;
        // The fixpoint clones the compiled entry before every
        // scan, label included: a 1MB count label on a 400-cell
        // chain grid was cloned once per round (6.4GB of copying
        // for sixteen such rules) while the scan charge priced
        // only cells (next18 audit). Charge the label bytes.
        let label = match entry {
            Compiled::Position { label, .. }
            | Compiled::Exclusion { label, .. }
            | Compiled::Construction { label, .. }
            | Compiled::Symmetry { label, .. }
            | Compiled::Tiling { label, .. }
            | Compiled::Count { label, .. }
            | Compiled::EqualDivision { label, .. }
            | Compiled::Adjacency { label, .. }
            | Compiled::Unsatisfiable { label } => label.len() as u128,
            Compiled::Nop => 0,
        };
        label
            + match entry {
                Compiled::Position { .. } => words + 16,
                // Cells/pairs Vec clone (8/16 bytes per entry)
                // plus a restrict mask clone per entry:
                // 2,000 full-grid exclusions on 100x100 took
                // 4.3s / 166MB before refusing, 500 proved in
                // 1.7s, while a full-budget count scan refuses
                // in 0.72s (next19 audit).
                Compiled::Exclusion { cells: cs, .. }
                | Compiled::Construction { cells: cs, .. } => cs.len() as u128 * (words + 28),
                Compiled::Symmetry { pairs, .. } => pairs.len() as u128 * (words * 2 + 20),
                // Per pair, every filled bit of each end is tested
                // against the other end's mask.
                Compiled::Tiling { pairs, .. } => {
                    pairs.len() as u128 * (tokens * words * 2 + words + 20)
                }
                Compiled::Count { .. } => cells * (words * 2 + 16),
                Compiled::EqualDivision { masks, .. } => {
                    // + per-mask clone allocation in the
                    // fixpoint entry clone (next19 audit).
                    (masks.len() as u128 + 1) * cells * (words + 4)
                        + masks.len() as u128 * (words * 2 + 24)
                }
                // Per cell: compiled-rule clone (one neighbour Vec
                // per cell), domain clone, neighbour scan, and (ban)
                // every first-mask bit tested against neighbours.
                Compiled::Adjacency { neighbours, .. } => {
                    let nb: u128 = neighbours.iter().map(|v| v.len() as u128).sum();
                    cells * (words * 4 + 88 + tokens * words / 8) + nb * 12
                }
                Compiled::Nop | Compiled::Unsatisfiable { .. } => 1,
            }
    }

    /// Iterate all propagators until no domain changes. Returns
    /// "proven" (all singleton) or "stalled". Exhausting the
    /// work budget is an `Err` here; callers distinguish it
    /// from a contradiction via `self.refusal`.
    fn fixpoint(&mut self) -> Result<&'static str, Contradiction> {
        loop {
            let mut changed = false;
            for i in 0..self.compiled.len() {
                // Charge before cloning: the clone of a compiled
                // adjacency rule is itself cells-sized, and a
                // refused scan must not pay it first.
                if !self.charge(self.scan_cost(&self.compiled[i])) {
                    return Err(Contradiction("work budget exhausted".to_string()));
                }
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
        refusal: prop.refusal.clone(),
    }
}

/// Preflight setup bounds + work estimate, decided before any
/// setup work (see `MAX_PROPAGATE_*`). Returns the typed
/// refusal, or the setup work units to seed the budget with.
/// The estimate itself is linear in the rule/parameter/alphabet
/// sizes the caller already allocated; every quadratic or
/// multiplicative term setup would pay is charged, per rule
/// kind, mirroring `Propagator::compile`.
fn setup_estimate(
    rules: &[Rule],
    width: usize,
    height: usize,
    colors: &[String],
    symbols: &[String],
) -> Result<u128, String> {
    let cells = width.checked_mul(height);
    if cells.is_none_or(|n| n > MAX_PROPAGATE_CELLS) {
        return Err(format!(
            "propagation grid {width}x{height} exceeds {MAX_PROPAGATE_CELLS} cells; \
             domain setup is not otherwise priced"
        ));
    }
    let cells = cells.unwrap_or(0) as u128;
    let pairs = colors.len().checked_mul(symbols.len());
    if pairs.is_none_or(|n| n > MAX_PROPAGATE_ALPHABET_PAIRS) {
        return Err(format!(
            "propagation alphabet pairs {}x{} exceed {MAX_PROPAGATE_ALPHABET_PAIRS}",
            colors.len(),
            symbols.len()
        ));
    }
    // Alphabet tokens must be usable block tokens: an empty or
    // delimiter-bearing colour/symbol (e.g. "a:b", "a b") can be
    // forced into a singleton domain by construction/count rules
    // that never name it, and reconstruction then panicked in
    // Block::new (next20 audit: 16/16 invalid tokens panicked).
    // Refuse typed before setup; valid tokens (incl. control-char
    // colours, which is_valid_token allows) are unaffected.
    if colors
        .iter()
        .chain(symbols.iter())
        .any(|t| !is_valid_token(t))
    {
        return Err(
            "propagation alphabet contains an empty or delimiter-bearing \
             token; alphabet tokens must be valid block tokens"
                .to_string(),
        );
    }
    if rules.len() > MAX_PROPAGATE_RULES {
        return Err(format!(
            "propagation rule list of {} exceeds {MAX_PROPAGATE_RULES} rules",
            rules.len()
        ));
    }
    let rule_bytes = |r: &Rule| {
        r.params
            .iter()
            .map(|(k, v)| k.len().saturating_add(v.len()))
            .fold(r.kind.len(), usize::saturating_add)
    };
    let param_bytes: usize = rules
        .iter()
        .map(rule_bytes)
        .fold(0usize, usize::saturating_add);
    if param_bytes > MAX_PROPAGATE_RULE_PARAM_BYTES {
        return Err(format!(
            "propagation rule kind+parameter bytes of {param_bytes} exceed \
             {MAX_PROPAGATE_RULE_PARAM_BYTES} bytes"
        ));
    }
    if let Some(big) = rules.iter().map(rule_bytes).max() {
        if big > MAX_PROPAGATE_RULE_BYTES {
            return Err(format!(
                "propagation single rule of {big} kind+parameter bytes exceeds \
                 {MAX_PROPAGATE_RULE_BYTES} bytes"
            ));
        }
    }
    let tokens = pairs.unwrap_or(0) as u128 + 1;
    let words = tokens.div_ceil(64);
    if cells * words > MAX_PROPAGATE_DOMAIN_WORDS {
        return Err(format!(
            "propagation domains of {cells} cells x {words} mask words exceed \
             {MAX_PROPAGATE_DOMAIN_WORDS} domain words"
        ));
    }
    // Setup work: quadratic alphabet dedup, token string
    // cloning (each colour cloned per symbol and vice versa,
    // charged at full byte length -- a long colour name is
    // cloned into every token, then again into every block of
    // a proven assignment, which the cells term prices), one
    // domain mask allocation per cell, parameter scanning and
    // compiled-label storage at full byte length.
    let color_bytes: u128 = colors.iter().map(|c| c.len() as u128).sum();
    let symbol_bytes: u128 = symbols.iter().map(|c| c.len() as u128).sum();
    // Escaped, not raw: assignment blocks serialise through
    // JSON escaping (control colour = 6x, next18 audit).
    let max_token_bytes = colors
        .iter()
        .map(|c| json_escaped_len(c))
        .max()
        .unwrap_or(0)
        + symbols
            .iter()
            .map(|c| json_escaped_len(c))
            .max()
            .unwrap_or(0);
    // Alphabet dedup compares strings pairwise; price the
    // bytes compared, not just the pair count (4,096 colours
    // of 4KB sharing a prefix compared 33GB while charged
    // 16.7M pairs, next18 audit).
    let max_color_len = colors.iter().map(|c| c.len()).max().unwrap_or(0) as u128;
    let max_symbol_len = symbols.iter().map(|c| c.len()).max().unwrap_or(0) as u128;
    let dedup = |n: usize, max_len: u128| (n as u128) * (n as u128) / 2 * max_len.max(1);
    let mut work: u128 = dedup(colors.len(), max_color_len)
        + dedup(symbols.len(), max_symbol_len)
        + color_bytes * symbols.len() as u128
        + symbol_bytes * colors.len() as u128
        + cells * (words + 8 + max_token_bytes)
        // Parameter bytes are scanned again in compile
        // (pre-screen + validator plain-token/token checks).
        + param_bytes as u128 * 3;
    let int = |rule: &Rule, key: &str| -> i64 {
        rule.get_opt(key).unwrap_or("").parse::<i64>().unwrap_or(0)
    };
    fn get<'a>(rule: &'a Rule, key: &str) -> &'a str {
        rule.get_opt(key).unwrap_or("")
    }
    for rule in rules {
        work += 64;
        if rule.kind.len() > MAX_RULE_KIND_BYTES || certainly_invalid(rule) {
            continue; // compiles to Unsatisfiable, materialises nothing
        }
        // No validator call here: it re-scanned every parameter
        // byte with Unicode class checks (twice per rule across
        // estimate + compile, ~400ms for sixteen 1MB values,
        // next18 audit). Charging a corrupt rule as if valid is
        // the safe direction -- it can only refuse typed in
        // setup instead of contradicting in compile, never
        // prove -- and compile still validates exactly.
        work += match rule.kind.as_str() {
            // Token membership + bit lookup scan the token list,
            // comparing colour/symbol strings byte by byte.
            "position" => {
                tokens * 2
                    + 2 * tokens * (get(rule, "color").len() + get(rule, "symbol").len()) as u128
            }
            "exclusion" => {
                let xs =
                    (int(rule, "x1").min(width as i64 - 1) - int(rule, "x0").max(0) + 1).max(0);
                let ys =
                    (int(rule, "y1").min(height as i64 - 1) - int(rule, "y0").max(0) + 1).max(0);
                xs as u128 * ys as u128 * 24
            }
            "construction" => {
                let (apex_x, apex_y, rows) =
                    (int(rule, "apex_x"), int(rule, "apex_y"), int(rule, "rows"));
                let fits = rows > 0
                    && apex_y >= 0
                    && apex_y.saturating_add(rows - 1) < height as i64
                    && apex_x.saturating_sub(rows - 1) >= 0
                    && apex_x.saturating_add(rows - 1) < width as i64;
                if fits && get(rule, "shape") == "pyramid" {
                    (rows as u128).pow(2) * 24
                } else {
                    0
                }
            }
            "symmetry" => cells * 16,
            // Degenerate period (0 in either axis) compiles
            // through a HashSet dedup: 3 hash inserts per cell
            // per rule, measured ~4.8x the CPU of the plain-push
            // path at the same charge (next22 audit: R=10 on
            // 1024x1024, cpu 4.82-5.06s before a late refusal,
            // vs 1.02s for period (1,1)). Price the inserts.
            "tiling" => {
                if int(rule, "period_x") == 0 || int(rule, "period_y") == 0 {
                    cells * 96
                } else {
                    cells * 24
                }
            }
            // One neighbour Vec allocation per cell.
            "adjacency_ban" | "adjacency_require" => {
                cells * 64
                    + tokens * 2
                    + tokens * (get(rule, "first").len() + get(rule, "second").len()) as u128
            }
            // A target mask scans every token and ORs a mask
            // per matching token (one symbol row / colour
            // column of the token table).
            "count" => {
                let matches = if get(rule, "target") == "color" {
                    symbols.len()
                } else {
                    colors.len()
                } as u128;
                // Target-mask construction compares the value
                // against every token: price bytes, not tokens
                // (3,200 rules x 10KB value x 4,096 tokens
                // compared 131GB, next18 audit).
                tokens + matches * words * 2 + tokens * get(rule, "value").len() as u128
            }
            "equal_division" => {
                let values = get(rule, "values").matches(',').count() as u128 + 1;
                let matches = if get(rule, "target") == "color" {
                    symbols.len()
                } else {
                    colors.len()
                } as u128;
                // Per value, compile also allocates a mask,
                // sorts for distinctness, clones + reprs the
                // value into the label, and the validator
                // splits/token-checks it: 2M one-byte values
                // charged 62M units took 4.4s / 430MB, and
                // three such rules 9.1s / 697MB before the
                // scan refusal (next19 audit; one long value
                // of the same bytes: 0.31s / 34MB). Price the
                // per-value compile work, not just its mask.
                values * (tokens + matches * words * 2 + 145)
                    + tokens * get(rule, "values").len() as u128
            }
            _ => 0,
        };
        if work > MAX_PROPAGATE_WORK {
            return Err(format!(
                "propagation setup estimate exceeds the work budget of \
                 {MAX_PROPAGATE_WORK} units; compiled rule structures are \
                 not otherwise priced"
            ));
        }
    }
    if work > MAX_PROPAGATE_WORK {
        return Err(format!(
            "propagation setup estimate exceeds the work budget of \
             {MAX_PROPAGATE_WORK} units; domain and alphabet setup are \
             not otherwise priced"
        ));
    }
    Ok(work)
}

/// Deterministic fixpoint propagation over per-cell domains.
/// Status "proven" / "stalled" / "contradiction" (see module
/// docs). `probe=false` skips singleton-consistency probing.
/// Degenerate inputs (zero size, empty alphabets/rules) return
/// "contradiction"; corrupt rules compile to unsatisfiable.
/// Over-bound setups and work-budget exhaustion return
/// "stalled" with a typed `refusal` (see `MAX_PROPAGATE_*`).
pub fn propagate(
    rules: &[Rule],
    width: usize,
    height: usize,
    colors: &[String],
    symbols: &[String],
    probe: bool,
) -> PropagationResult {
    // Degenerate inputs are a contradiction, never "proven" and
    // never a panic (was: panic on zero size / empty alphabets).
    let degenerate = |status: &str, refusal: Option<String>| PropagationResult {
        status: status.to_string(),
        assignment: None,
        steps: Vec::new(),
        n_steps: 0,
        cells_forced: 0,
        cells_total: width.saturating_mul(height),
        refusal,
    };
    if width == 0 || height == 0 || colors.is_empty() || symbols.is_empty() || rules.is_empty() {
        return degenerate("contradiction", None);
    }
    // Declared setup bounds, decided before any setup work:
    // nothing else prices domain/compiled-structure setup or
    // fixpoint scanning (see MAX_PROPAGATE_*). A refusal is
    // "stalled" plus a typed reason -- never a verdict.
    let setup_work = match setup_estimate(rules, width, height, colors, symbols) {
        Ok(work) => work,
        Err(reason) => return degenerate("stalled", Some(reason)),
    };
    let mut prop = Propagator::new(rules, width, height, colors, symbols, setup_work);
    let status = match prop.fixpoint() {
        Ok(status) => status,
        Err(_) if prop.refusal.is_some() => return result_from(&prop, "stalled"),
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
            Err(_) if prop.refusal.is_some() => result_from(&prop, "stalled"),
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
                // The trial domain clone is per-probe setup;
                // the trial fixpoint charges its own scans.
                if !prop.charge(prop.n_cells as u128 * (prop.words as u128 + 8)) {
                    return Err(Contradiction("work budget exhausted".to_string()));
                }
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
                if prop.refusal.is_some() {
                    // Budget exhaustion is not a refutation of
                    // this token; never remove on its basis.
                    return Err(Contradiction("work budget exhausted".to_string()));
                }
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
    if ideal.width != width || ideal.height != height || ideal.n_filled() == 0 {
        return PropagationResult {
            status: "stalled".to_string(),
            assignment: None,
            steps: Vec::new(),
            n_steps: 0,
            cells_forced: 0,
            cells_total: width.saturating_mul(height),
            refusal: None,
        };
    }
    let result = propagate(rules, width, height, colors, symbols, probe);
    if result.status != "proven" {
        return result;
    }
    // Price the checker pass before running it: try_check_rule
    // compares each rule's value against every filled cell
    // (and equal_division dedups its values pairwise), work
    // the propagation budget never charged -- 1,000 count
    // rules with a 10KB common-prefix value on a proven
    // 50x50 grid compared 25GB in the checker, 4.2s total
    // vs 1.1s propagate-only (next19 audit). Over-estimate
    // is the safe direction: stalled + typed refusal, never
    // a proven verdict on unchecked rules.
    {
        let assignment_ref = result
            .assignment
            .as_ref()
            .expect("proven result carries an assignment");
        let filled = assignment_ref.n_filled() as u128;
        let max_block = assignment_ref
            .filled_cells()
            .iter()
            .map(|b| (b.color.len() + b.symbol.len()) as u128)
            .max()
            .unwrap_or(0);
        let mut estimate = filled * (max_block + 16);
        for rule in rules {
            let max_param = rule
                .params
                .iter()
                .map(|(k, v)| (k.len() + v.len()) as u128)
                .max()
                .unwrap_or(0);
            let param_bytes: u128 = rule
                .params
                .iter()
                .map(|(k, v)| (k.len() + v.len()) as u128)
                .sum();
            estimate += filled * (max_param + max_block + 16) * 8 + param_bytes * 4;
            // Every checker except position scans the stored grid
            // (filled_cells / storage iteration), priced here by
            // cells_total, not filled: 20,000 satisfied percentage
            // or mixed rules (Nop in propagation) on a 512x512 grid
            // with filled=1 proved in 7.4s+ of checker storage
            // scans charged ~500 units/rule (next20 audit; measured
            // ~9ns per stored cell per rule, budget unit ~2.7ns).
            // Position checkers are O(1), so private position pins
            // on large grids stay exempt.
            if rule.kind != "position" {
                estimate += result.cells_total as u128 * 4;
                // Count/exclusion checkers are also not free per
                // rule on a 1x1 grid (cells term = 4): next24
                // audit prove_unique 760,000 count rules (just
                // under budget at ~352 units/rule) median cpu
                // 2.73s and 1,000,000 exclusion rules (~236
                // units/rule) median cpu 3.29s, both crossing
                // the 2.50s underpricing bar; exclusion+count
                // and exclusion+position combos also crossed.
                // Price per-rule checker work kind-specifically:
                // count +160 caps admitted at ~524k, exclusion
                // +240 caps at ~563k (500k legit scale of each
                // still admitted).
                if rule.kind == "count" {
                    estimate += 160;
                } else if rule.kind == "exclusion" {
                    estimate += 240;
                } else if rule.kind == "construction"
                    || rule.kind == "mixed"
                    || rule.kind == "percentage"
                {
                    // next25 audit: pure kinds stayed under the
                    // 2.50s underpricing bar at max admitted R
                    // (construction 699k median cpu 2.27s, mixed
                    // 678k 2.18s, percentage 746k 1.90s) but an
                    // INTERLEAVED construction+mixed+percentage
                    // combo just under the summed checker budget
                    // took median cpu 2.55s (blocked same trio
                    // 2.08s; interleaving defeats checker cache/
                    // branch locality). Price these three kinds
                    // +80 units/rule: caps admitted at ~578k /
                    // ~564k / ~610k (500k legit scale of each
                    // still admitted).
                    estimate += 80;
                }
            } else {
                // Position checker is O(1) in cells but not free
                // per rule: validator + token lookup per pin.
                // next23 audit: prove_unique with 850,000 pins on
                // 1x1 (just under checker budget at ~300
                // units/rule) took median cpu 2.68s vs 1.16s
                // propagate-only, crossing the 2.50s underpricing
                // bar. Price the per-pin checker work: +160
                // units/rule caps admitted pins at ~583k
                // (500k legit scale still admitted).
                estimate += 160;
            }
            if rule.kind == "equal_division" {
                if let Some(values) = rule.get_opt("values") {
                    let count = values.matches(',').count() as u128 + 1;
                    estimate += count * values.len() as u128;
                }
            }
            if estimate > MAX_PROPAGATE_WORK {
                return PropagationResult {
                    status: "stalled".to_string(),
                    assignment: None,
                    steps: result.steps,
                    n_steps: result.n_steps,
                    cells_forced: result.cells_forced,
                    cells_total: result.cells_total,
                    refusal: Some(format!(
                        "prove_unique checker estimate exceeds the work budget of \
                         {MAX_PROPAGATE_WORK} units; rule checking against the \
                         assignment is not otherwise priced"
                    )),
                };
            }
        }
    }
    let assignment = result
        .assignment
        .clone()
        .expect("proven result carries an assignment");
    let bad = rules.iter().any(|r| {
        try_check_rule(r, &assignment)
            .map(|v| !v.satisfied)
            .unwrap_or(true)
    });
    if bad || assignment != *ideal {
        return PropagationResult {
            status: "stalled".to_string(),
            assignment: None,
            steps: result.steps,
            n_steps: result.n_steps,
            cells_forced: result.cells_forced,
            cells_total: result.cells_total,
            refusal: result.refusal,
        };
    }
    result
}

// ---------------------------------------------------------------------------
// Declared completeness scope (2026-12-23; lean/PropagatorCompleteness.lean)
// ---------------------------------------------------------------------------

/// Completeness scope of a propagation certificate, declared so no
/// caller can read more into a result than is proved. Completeness
/// (forced cells = derived cells, derivation = certificate, no
/// branching needed) is claimed ONLY for definite-Horn / forced-cell
/// encodings: every clause has at most one positive literal. Outside
/// that class propagation is sound but incomplete -- two cells with
/// clauses `[(x0|x1), (!x0|x1), (x0|!x1)]` have the unique solution
/// (true, true) yet unit propagation derives nothing, and this
/// module's general drawing propagator likewise stalls on some
/// unique tasks (`lean/Propagation.lean`, refutation R1;
/// percentage/mixed rules are not propagated at all). A "stalled"
/// result therefore NEVER means "not unique", in either scope:
/// uniqueness beyond Horn rests on the construction certificate or
/// exhaustive search, different evidence, not a derivation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompletenessScope {
    /// Every clause has at most one positive literal: propagation
    /// completeness is proved (least model; forced = derived).
    HornForcedCell,
    /// Some clause has two or more positive literals (or the
    /// encoding is empty): soundness only, no completeness claim.
    OutsideHorn,
}

impl CompletenessScope {
    /// True iff propagation completeness is claimed in this scope.
    pub fn completeness_claimed(self) -> bool {
        matches!(self, CompletenessScope::HornForcedCell)
    }

    /// The kind of uniqueness evidence a certificate in this scope
    /// may carry, named so the two are never conflated.
    pub fn certificate_kind(self) -> &'static str {
        match self {
            CompletenessScope::HornForcedCell => "horn-derivation",
            CompletenessScope::OutsideHorn => {
                "construction-or-exhaustive (not propagation-complete)"
            }
        }
    }

    /// Whether a stalled propagation proves non-uniqueness. Never:
    /// incompleteness outside Horn and the general propagator's
    /// documented stalls both refute that reading.
    pub fn stalled_means_nonunique(self) -> bool {
        false
    }
}

/// One-line boundary statement for certificate detail strings.
pub const COMPLETENESS_SCOPE_BOUNDARY: &str = "propagation completeness \
    claimed only for Horn/forced-cell encodings; outside Horn sound \
    but incomplete, stalled never means non-unique \
    (lean/PropagatorCompleteness.lean)";

/// Declare the completeness scope of a clause encoding given as
/// `(positive_literals, negative_literals)` per clause. Horn iff the
/// encoding is non-empty and every clause has at most one positive
/// literal; an empty encoding claims nothing (conservative). This
/// classifies an encoding a family presents as clauses; it does not
/// assert that arbitrary drawing rule kinds encode as Horn clauses.
pub fn declare_clause_encoding_scope(clause_sign_counts: &[(usize, usize)]) -> CompletenessScope {
    if !clause_sign_counts.is_empty() && clause_sign_counts.iter().all(|&(pos, _)| pos <= 1) {
        CompletenessScope::HornForcedCell
    } else {
        CompletenessScope::OutsideHorn
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use engine_core::program::Rule;

    mod scope_tests {
        use super::*;

        #[test]
        fn horn_scope_claims_completeness_outside_does_not() {
            // Forced-cell shapes: facts, body->head, goal clauses.
            let horn = declare_clause_encoding_scope(&[(1, 0), (1, 2), (0, 3)]);
            assert_eq!(horn, CompletenessScope::HornForcedCell);
            assert!(horn.completeness_claimed());
            assert_eq!(horn.certificate_kind(), "horn-derivation");
            // The Lean counterexample: unique solution (true, true),
            // one non-Horn clause, propagation derives nothing.
            let counter = declare_clause_encoding_scope(&[(2, 0), (1, 1), (1, 1)]);
            assert_eq!(counter, CompletenessScope::OutsideHorn);
            assert!(!counter.completeness_claimed());
            // Empty encoding claims nothing; stalled never refutes
            // uniqueness in either scope.
            assert_eq!(
                declare_clause_encoding_scope(&[]),
                CompletenessScope::OutsideHorn
            );
            assert!(!horn.stalled_means_nonunique());
            assert!(!counter.stalled_means_nonunique());
            assert!(COMPLETENESS_SCOPE_BOUNDARY.contains("only for Horn"));
        }

        #[test]
        fn scope_classifier_fuzz_matches_spec() {
            // Deterministic LCG fuzz: 20,000 random encodings checked
            // against the spec (non-empty and every pos <= 1 iff Horn).
            let mut state: u64 = 0x2026_1223_5eed_u64;
            let mut next = move || {
                state = state
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                (state >> 33) as usize
            };
            for _ in 0..20_000 {
                let n = next() % 9;
                let clauses: Vec<(usize, usize)> =
                    (0..n).map(|_| (next() % 4, next() % 4)).collect();
                let expect_horn = !clauses.is_empty() && clauses.iter().all(|&(p, _)| p <= 1);
                let scope = declare_clause_encoding_scope(&clauses);
                assert_eq!(
                    scope == CompletenessScope::HornForcedCell,
                    expect_horn,
                    "clauses={clauses:?}"
                );
                assert_eq!(scope.completeness_claimed(), expect_horn);
                assert!(!scope.stalled_means_nonunique());
            }
        }
    }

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

    #[test]
    fn setup_bounds_are_typed_refusals() {
        // Regression (next16 safety): propagate priced nothing
        // -- 4096x4096 cells with one no-op rule cost ~4s /
        // ~900MiB of domain setup, a 50,000-symbol alphabet on
        // 2x2 ~10s of quadratic dedup, 2,000 adjacency rules on
        // 64x64 ~22s / ~820MiB of compiled neighbour lists, and
        // 20,000 count rules on 100x100 ~8s of fixpoint
        // scanning. Above the declared MAX_PROPAGATE_* bounds
        // (or the deterministic work budget) the answer is a
        // typed refusal: "stalled", no assignment, reason
        // named, decided before setup; in-bound behaviour is
        // the fingerprint-verified unchanged path.
        let (colors, symbols) = alphabets();
        let nop = vec![Rule::from_pairs(
            "percentage",
            &[
                ("target", "color"),
                ("value", "red"),
                ("p", "50"),
                ("op", "=="),
            ],
        )];
        // Oversize grid.
        let out = propagate(&nop, MAX_PROPAGATE_CELLS + 1, 1, &colors, &symbols, false);
        assert_eq!(out.status, "stalled");
        assert!(out.assignment.is_none());
        assert!(out.refusal.as_deref().is_some_and(|r| r.contains("cells")));
        // Oversize alphabet (pairs bound), small grid.
        let big_symbols: Vec<String> = (0..=MAX_PROPAGATE_ALPHABET_PAIRS)
            .map(|i| format!("s{i}"))
            .collect();
        let out = propagate(&nop, 2, 2, &colors[..1], &big_symbols, false);
        assert_eq!(out.status, "stalled");
        assert!(out.refusal.as_deref().is_some_and(|r| r.contains("pairs")));
        // Domain-words interaction: in-bound cells and pairs,
        // multiplicative domain masks.
        let colors64: Vec<String> = (0..64).map(|i| format!("c{i}")).collect();
        let symbols64: Vec<String> = (0..64).map(|i| format!("s{i}")).collect();
        let out = propagate(&nop, 1000, 1000, &colors64, &symbols64, false);
        assert_eq!(out.status, "stalled");
        assert!(out
            .refusal
            .as_deref()
            .is_some_and(|r| r.contains("domain words")));
        // Compiled-structure work: adjacency rules each
        // materialise one neighbour Vec per cell.
        let many_adjacency: Vec<Rule> = (0..5_000)
            .map(|_| {
                Rule::from_pairs(
                    "adjacency_ban",
                    &[
                        ("first", "color:red"),
                        ("second", "color:blue"),
                        ("direction", "any"),
                        ("radius", "1"),
                    ],
                )
            })
            .collect();
        let out = propagate(&many_adjacency, 64, 64, &colors, &symbols, false);
        assert_eq!(out.status, "stalled");
        assert!(out
            .refusal
            .as_deref()
            .is_some_and(|r| r.contains("work budget")));
        // Equal-division compile work: values x tokens masks.
        let values = "c0".to_string() + &",c0".repeat(50_000);
        let equaldiv = vec![Rule::from_pairs(
            "equal_division",
            &[
                ("target", "color"),
                ("values", values.as_str()),
                ("each", "1"),
            ],
        )];
        let out = propagate(&equaldiv, 2, 2, &colors64, &symbols64, false);
        assert_eq!(out.status, "stalled");
        assert!(out
            .refusal
            .as_deref()
            .is_some_and(|r| r.contains("work budget")));
        // Fixpoint scan work: one tiling rule over a 4096-pair
        // palette tests every filled bit of every pair; the
        // scan charge refuses it before the first round.
        let tiling = vec![Rule::from_pairs(
            "tiling",
            &[("period_x", "1"), ("period_y", "1")],
        )];
        let out = propagate(&tiling, 64, 64, &colors64, &symbols64, false);
        assert_eq!(out.status, "stalled");
        assert!(out
            .refusal
            .as_deref()
            .is_some_and(|r| r.contains("work budget")));
        // Oversize rule-parameter bytes (one huge values list).
        let huge_values = "r".repeat(MAX_PROPAGATE_RULE_PARAM_BYTES + 1);
        let huge_rule = vec![Rule {
            kind: "equal_division".into(),
            params: vec![
                ("target".into(), "color".into()),
                ("values".into(), huge_values),
                ("each".into(), "1".into()),
            ],
        }];
        let out = propagate(&huge_rule, 2, 2, &colors, &symbols, false);
        assert_eq!(out.status, "stalled");
        assert!(out.refusal.as_deref().is_some_and(|r| r.contains("bytes")));
        // prove_unique surfaces the same refusal, never proven.
        let ideal = Drawing::from_cells(MAX_PROPAGATE_CELLS + 1, 1, [Block::new(0, 0, "red", "*")]);
        let out = prove_unique(
            &nop,
            &ideal,
            MAX_PROPAGATE_CELLS + 1,
            1,
            &colors,
            &symbols,
            false,
        );
        assert_eq!(out.status, "stalled");
        assert!(out.refusal.is_some());
        // Refusal JSON carries the typed reason.
        assert!(out.to_json().contains("\"refusal\":"));
    }

    #[test]
    fn in_bound_result_fingerprint_unchanged() {
        // Exact pre-patch JSON (captured 2026-12-24): in-bound
        // results carry no refusal and serialise identically.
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
        let out = prove_unique(&rules, &ideal, 2, 1, &colors, &symbols, true);
        assert_eq!(out.status, "proven");
        assert!(out.refusal.is_none());
        assert_eq!(
            out.to_json(),
            "{\"status\": \"proven\", \"assignment\": {\"width\": 2, \"height\": 1, \
             \"cells\": [{\"x\": 0, \"y\": 0, \"color\": \"red\", \"symbol\": \"*\"}]}, \
             \"steps\": [\"position (0,0)=red:*: cell (0,0) restricted to 1 value(s)\", \
             \"exclusion (1,0)-(1,0): cell (1,0) restricted to 1 value(s)\"], \
             \"n_steps\": 2, \"cells_forced\": 2, \"cells_total\": 2}"
        );
        // Degenerate inputs keep their pre-patch channel:
        // contradiction, no refusal.
        let out = propagate(&[], 1, 1, &colors, &symbols, false);
        assert_eq!(out.status, "contradiction");
        assert!(out.refusal.is_none());
    }

    #[test]
    fn adversarial_label_alphabet_kind_amplification_20261224() {
        // Step-label amplification: a 10KB count value on a
        // ~100k-cell grid produced ~1GB of certificate steps
        // (label cloned per restriction) from a 10KB input.
        // Now the label bytes are charged per restriction and
        // the alphabet bytes per proven block, so this refuses
        // typed before setup instead of proving with the steps.
        let value = "x".repeat(10_000);
        let colors = vec![value.clone()];
        let symbols = vec!["*".to_string()];
        let rules = vec![Rule::from_pairs(
            "count",
            &[
                ("target", "color"),
                ("value", value.as_str()),
                ("n", "99856"),
                ("op", "=="),
            ],
        )];
        let out = propagate(&rules, 316, 316, &colors, &symbols, false);
        assert_eq!(out.status, "stalled");
        assert!(out.assignment.is_none());
        assert!(out
            .refusal
            .as_deref()
            .is_some_and(|r| r.contains("work budget")));
        assert!(out.steps.iter().map(|s| s.len()).sum::<usize>() < 1_000_000);
        // Alphabet amplification with a small label: count by
        // symbol, huge colour cloned into every proven block.
        let colors = vec!["y".repeat(10_000)];
        let rules = vec![Rule::from_pairs(
            "count",
            &[
                ("target", "symbol"),
                ("value", "*"),
                ("n", "99856"),
                ("op", "=="),
            ],
        )];
        let out = propagate(&rules, 316, 316, &colors, &symbols, false);
        assert_eq!(out.status, "stalled");
        assert!(out.assignment.is_none());
        assert!(out.refusal.is_some());
        // Kind bytes: twenty 1MB control-char kinds were
        // unpriced and cost ~7s of validator repr-escaping.
        // Now kind bytes count toward the byte bounds and an
        // over-long kind compiles unsatisfiable un-echoed.
        let (colors, symbols) = alphabets();
        let forged: Vec<Rule> = (0..20)
            .map(|_| Rule {
                kind: "\u{1}".repeat(1_000_000),
                params: Vec::new(),
            })
            .collect();
        let out = propagate(&forged, 2, 2, &colors, &symbols, false);
        assert_eq!(out.status, "contradiction");
        assert!(out.assignment.is_none());
        // A single rule above the per-rule byte bound refuses
        // typed, even under the total bound.
        let big_rule = vec![Rule {
            kind: "equal_division".into(),
            params: vec![
                ("target".into(), "color".into()),
                ("values".into(), "r".repeat(MAX_PROPAGATE_RULE_BYTES + 1)),
                ("each".into(), "1".into()),
            ],
        }];
        let out = propagate(&big_rule, 2, 2, &colors, &symbols, false);
        assert_eq!(out.status, "stalled");
        assert!(out.refusal.as_deref().is_some_and(|r| r.contains("bytes")));
        // In-bound long-ish alphabet still proves identically:
        // 100-byte colour on a small grid is priced, not banned.
        let color = "c".repeat(100);
        let colors = vec![color.clone()];
        let rules = vec![Rule::from_pairs(
            "count",
            &[
                ("target", "color"),
                ("value", color.as_str()),
                ("n", "4"),
                ("op", "=="),
            ],
        )];
        let out = propagate(&rules, 2, 2, &colors, &["*".to_string()], false);
        assert_eq!(out.status, "proven");
        assert!(out.refusal.is_none());
    }

    #[test]
    fn adversarial_clone_compare_escape_validator_20261225() {
        // H1 label clone per probe trial: sixteen 1MB count
        // labels on a stalled 5x5 grid are cloned by every
        // probing fixpoint (75 trials, 1.2GB of copying) while
        // the scan charge priced only cells; now it refuses.
        let value = "x".repeat(1_000_000);
        let rules: Vec<Rule> = (0..16)
            .map(|_| {
                Rule::from_pairs(
                    "count",
                    &[
                        ("target", "color"),
                        ("value", value.as_str()),
                        ("n", "0"),
                        ("op", "=="),
                    ],
                )
            })
            .collect();
        let (colors, _symbols) = alphabets();
        let out = propagate(&rules, 5, 5, &colors, &["*".to_string()], true);
        assert_eq!(out.status, "stalled");
        assert!(out.refusal.is_some());
        // H2 compile compare bytes: count value compared against
        // every token; long common-prefix value refuses in setup.
        let colors64: Vec<String> = (0..64)
            .map(|i| format!("{}{}", "x".repeat(9_999), (b'a' + (i % 26) as u8) as char))
            .collect();
        let symbols64: Vec<String> = (0..64).map(|i| format!("s{i}")).collect();
        let value = format!("{}!", "x".repeat(9_999));
        let rules: Vec<Rule> = (0..3200)
            .map(|_| {
                Rule::from_pairs(
                    "count",
                    &[
                        ("target", "color"),
                        ("value", value.as_str()),
                        ("n", "0"),
                        ("op", "=="),
                    ],
                )
            })
            .collect();
        let out = propagate(&rules, 1, 1, &colors64, &symbols64, false);
        assert_eq!(out.status, "stalled");
        assert!(out.refusal.is_some());
        // H2b alphabet dedup compare bytes.
        let many: Vec<String> = (0..4096)
            .map(|i| format!("{}{i:04}", "x".repeat(3996)))
            .collect();
        let rules = vec![Rule::from_pairs(
            "count",
            &[
                ("target", "symbol"),
                ("value", "*"),
                ("n", "1"),
                ("op", "=="),
            ],
        )];
        let out = propagate(&rules, 1, 1, &many, &["*".to_string()], false);
        assert_eq!(out.status, "stalled");
        assert!(out.refusal.is_some());
        // H3 JSON escape: control-char colour escapes 6x in the
        // assignment JSON; priced escaped, this refuses typed
        // instead of proving with a 600MB serialisation
        // (at 50x50 the escaped charge is 150M units, in budget).
        let colors = vec!["\u{1}".repeat(10_000)];
        let rules = vec![Rule::from_pairs(
            "count",
            &[
                ("target", "symbol"),
                ("value", "*"),
                ("n", "10000"),
                ("op", "=="),
            ],
        )];
        let out = propagate(&rules, 100, 100, &colors, &["*".to_string()], false);
        assert_eq!(out.status, "stalled");
        assert!(out.refusal.is_some());
        // H4 validator label: hand-built invalid rules with a
        // huge control-char value contradict with a bounded
        // label, never a repr-escaped echo (status only here;
        // the timing regression is in the next18 evidence).
        let mut bad = "\u{1}".repeat(1_000_000);
        bad.push(' ');
        let rules: Vec<Rule> = (0..4)
            .map(|_| Rule {
                kind: "count".into(),
                params: vec![
                    ("n".into(), "0".into()),
                    ("op".into(), "==".into()),
                    ("target".into(), "color".into()),
                    ("value".into(), bad.clone()),
                ],
            })
            .collect();
        let (colors, symbols) = alphabets();
        let out = propagate(&rules, 2, 2, &colors, &symbols, false);
        assert_eq!(out.status, "contradiction");
        assert!(out.assignment.is_none());
        // In-bound legit still proves identically.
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
        let (colors, symbols) = alphabets();
        let out = propagate(&rules, 2, 1, &colors, &symbols, true);
        assert_eq!(out.status, "proven");
        assert!(out.refusal.is_none());
    }

    #[test]
    fn adversarial_eqdiv_validator_checker_20261225() {
        // next19: 2M one-byte equal_division values refuse typed
        // in setup (per-value compile work priced), not proven
        // after 4.4s / 430MB of mask/sort/label allocation.
        let values = vec!["a"; 2_000_000].join(",");
        let rules = vec![Rule::from_pairs(
            "equal_division",
            &[
                ("target", "color"),
                ("values", values.as_str()),
                ("each", "0"),
            ],
        )];
        let out = propagate(
            &rules,
            1,
            1,
            &["red".to_string()],
            &["*".to_string()],
            false,
        );
        assert_eq!(out.status, "stalled");
        assert!(out.refusal.is_some());
        // next19: control-char kind/key/value at any length
        // contradict with a bounded label (no repr echo).
        let rules: Vec<Rule> = (0..1000)
            .map(|_| Rule {
                kind: "\u{1}".repeat(64),
                params: vec![],
            })
            .collect();
        let (colors, symbols) = alphabets();
        let out = propagate(&rules, 2, 2, &colors, &symbols, false);
        assert_eq!(out.status, "contradiction");
        assert!(out.refusal.is_none());
        // next19: prove_unique checker work is priced; a proven
        // grid whose checker would compare long values against
        // every filled cell per rule refuses typed, never
        // "proven" unchecked.
        let (g, l, r) = (20usize, 2000usize, 200usize);
        let color = "x".repeat(l);
        let value = format!("{}!", "x".repeat(l - 1));
        let n = (g * g).to_string();
        let mut rules = vec![Rule::from_pairs(
            "count",
            &[
                ("target", "color"),
                ("value", color.as_str()),
                ("n", n.as_str()),
                ("op", "=="),
            ],
        )];
        for _ in 0..r {
            rules.push(Rule::from_pairs(
                "count",
                &[
                    ("target", "color"),
                    ("value", value.as_str()),
                    ("n", "0"),
                    ("op", "=="),
                ],
            ));
        }
        let mut blocks = Vec::new();
        for y in 0..g {
            for x in 0..g {
                blocks.push(Block::new(x, y, color.clone(), "*".to_string()));
            }
        }
        let ideal = Drawing::from_cells(g, g, blocks);
        let out = prove_unique(&rules, &ideal, g, g, &[color], &["*".to_string()], false);
        assert_eq!(out.status, "stalled");
        assert!(out.refusal.is_some());
    }

    #[test]
    fn adversarial_invalid_alphabet_and_checker_scan_20261225() {
        // next20: invalid alphabet tokens refuse typed, never panic
        // in reconstruction (16/16 panicked before the gate).
        for tok in ["", "a b", "a:b", "a,b", "a=b", "a|b", "a;b", "a\tb"] {
            let rules = vec![Rule::from_pairs(
                "construction",
                &[
                    ("shape", "pyramid"),
                    ("apex_x", "0"),
                    ("apex_y", "0"),
                    ("rows", "1"),
                ],
            )];
            let out = propagate(&rules, 1, 1, &[tok.to_string()], &["*".to_string()], false);
            assert_eq!(out.status, "stalled", "tok={tok:?}");
            assert!(out.refusal.is_some(), "tok={tok:?}");
            let out = propagate(
                &rules,
                1,
                1,
                &["red".to_string()],
                &[tok.to_string()],
                false,
            );
            assert_eq!(out.status, "stalled", "tok={tok:?}");
            assert!(out.refusal.is_some(), "tok={tok:?}");
        }
        // next20: prove_unique checker storage scan is priced by
        // cells_total for non-position rules: many satisfied
        // percentage rules on a mostly-empty grid refuse typed
        // instead of scanning the stored grid per rule unpriced.
        let g = 512usize;
        let gm = (g - 1).to_string();
        let mut rules = vec![
            Rule::from_pairs(
                "exclusion",
                &[("x0", "1"), ("y0", "0"), ("x1", &gm), ("y1", &gm)],
            ),
            Rule::from_pairs(
                "exclusion",
                &[("x0", "0"), ("y0", "1"), ("x1", "0"), ("y1", &gm)],
            ),
            Rule::from_pairs(
                "position",
                &[("x", "0"), ("y", "0"), ("color", "red"), ("symbol", "*")],
            ),
        ];
        for _ in 0..20_000 {
            rules.push(Rule::from_pairs(
                "percentage",
                &[
                    ("target", "color"),
                    ("value", "blue"),
                    ("p", "0"),
                    ("op", "=="),
                ],
            ));
        }
        let ideal = Drawing::from_cells(g, g, vec![Block::new(0, 0, "red", "*")]);
        let out = prove_unique(
            &rules,
            &ideal,
            g,
            g,
            &["red".to_string(), "blue".to_string()],
            &["*".to_string()],
            false,
        );
        assert_eq!(out.status, "stalled");
        assert!(out.refusal.is_some());
    }

    #[test]
    fn adversarial_corrupt_rules_never_prove() {
        let (colors, symbols) = alphabets();
        // Unknown axis compiled as horizontal before: proven.
        let rules = vec![
            Rule::from_pairs("symmetry", &[("axis", "diagonal")]),
            Rule::from_pairs(
                "position",
                &[("x", "0"), ("y", "0"), ("color", "red"), ("symbol", "*")],
            ),
            Rule::from_pairs(
                "exclusion",
                &[("x0", "1"), ("y0", "0"), ("x1", "1"), ("y1", "0")],
            ),
        ];
        assert_eq!(
            propagate(&rules, 2, 1, &colors, &symbols, false).status,
            "contradiction"
        );
        let ideal = Drawing::from_cells(2, 1, [Block::new(0, 0, "red", "*")]);
        assert_ne!(
            prove_unique(&rules, &ideal, 2, 1, &colors, &symbols, false).status,
            "proven"
        );
        // Unknown kind / bad integer / degenerate inputs.
        let bogus = vec![Rule {
            kind: "bogus".into(),
            params: vec![],
        }];
        assert_eq!(
            propagate(&bogus, 1, 1, &colors, &symbols, false).status,
            "contradiction"
        );
        assert_eq!(
            propagate(&[], 1, 1, &colors, &symbols, false).status,
            "contradiction"
        );
        assert_eq!(
            propagate(&rules, 0, 1, &colors, &symbols, false).status,
            "contradiction"
        );
        assert_eq!(
            propagate(&rules, 2, 1, &[], &symbols, false).status,
            "contradiction"
        );
        // Empty ideal never proven.
        assert_ne!(
            prove_unique(
                &rules[1..],
                &Drawing::empty(2, 1),
                2,
                1,
                &colors,
                &symbols,
                false
            )
            .status,
            "proven"
        );
    }
}
