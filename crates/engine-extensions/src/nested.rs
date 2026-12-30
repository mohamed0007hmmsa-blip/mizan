//! Nested request-in-request-in-plan tasks and the six
//! attack-search criteria (Mohamed, 2026-12-18).
//!
//! A general attack encrypts a request inside a request inside
//! a plan: the outer plan contains an inner relational request,
//! whose solution is the key context for the next inner request,
//! and so on to a manually or automatically chosen depth. Each
//! layer is a dynamic relational-rules task with its own proven
//! unique ideal, generated witness-first in the same moment as
//! its question; the nested composition therefore has exactly
//! one ideal (product of uniques, `lean/NestedAttack.lean`).
//!
//! Adversarial search is its own criterion, not the headline:
//! six attack criteria each search a different axis for the
//! model's thinking flaw. Attack results are always labelled
//! `headline=false` and reported separately from the fixed
//! ruler; ordinary measurement keeps fixed/random/dynamic/
//! manual seed modes. A successful attack is bounded failure
//! evidence under a stated budget, never proof of absolute
//! superiority or of general intelligence (refuted in Lean).

use crate::extension::{
    param, reject_unknown_params, ExtensionParams, ExtensionScore, ExtensionTask, TaskExtension,
};
use crate::relational::RelationalRules;

/// The six attack-search criteria. Each is a separate
/// criterion with its own search axis and report; none of them
/// is, or enters, the headline fixed-ruler score.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AttackCriterion {
    /// Search seeds until a flaw seed is found.
    SeedSearch,
    /// Escalate difficulty level until inference breaks.
    DifficultyEscalation,
    /// Target the diagnosed flaw axis (plan/execution/colour).
    FlawTargeting,
    /// Deepen request-in-request nesting.
    NestedDepth,
    /// Densify interacting rules per shape.
    RuleDensity,
    /// Interlock colour law with shape law harder.
    CrossLawInterlock,
}

impl AttackCriterion {
    /// All six criteria, in canonical order.
    pub const ALL: [AttackCriterion; 6] = [
        AttackCriterion::SeedSearch,
        AttackCriterion::DifficultyEscalation,
        AttackCriterion::FlawTargeting,
        AttackCriterion::NestedDepth,
        AttackCriterion::RuleDensity,
        AttackCriterion::CrossLawInterlock,
    ];

    /// Stable machine name.
    pub fn name(&self) -> &'static str {
        match self {
            AttackCriterion::SeedSearch => "seed-search",
            AttackCriterion::DifficultyEscalation => "difficulty-escalation",
            AttackCriterion::FlawTargeting => "flaw-targeting",
            AttackCriterion::NestedDepth => "nested-depth",
            AttackCriterion::RuleDensity => "rule-density",
            AttackCriterion::CrossLawInterlock => "cross-law-interlock",
        }
    }

    /// Parse a criterion name.
    pub fn parse(text: &str) -> Result<AttackCriterion, String> {
        AttackCriterion::ALL
            .iter()
            .copied()
            .find(|c| c.name() == text)
            .ok_or_else(|| {
                format!(
                    "unknown attack criterion {text:?} (expected {})",
                    AttackCriterion::ALL
                        .iter()
                        .map(|c| c.name())
                        .collect::<Vec<_>>()
                        .join("|")
                )
            })
    }
}

/// Parsed nested-task options: extreme dynamic composition
/// controls, every axis manual or automatic.
#[derive(Clone, Debug)]
struct Options {
    depth: usize,
    level: usize,
    criterion: AttackCriterion,
    seed_mode: String,
    size: Option<usize>,
    symbols: Option<usize>,
    rules: Option<usize>,
    order: String,
}

impl Options {
    fn parse(params: &ExtensionParams) -> Result<Options, String> {
        reject_unknown_params(
            params,
            &[
                "depth",
                "level",
                "criterion",
                "seed_mode",
                "size",
                "symbols",
                "rules",
                "order",
            ],
            "nested-attack",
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
        let seed_mode = param(params, "seed_mode").unwrap_or("dynamic").to_string();
        if !matches!(
            seed_mode.as_str(),
            "fixed" | "random" | "dynamic" | "manual"
        ) {
            return Err(format!(
                "unknown seed_mode {seed_mode:?} (expected fixed|random|dynamic|manual)"
            ));
        }
        let order = param(params, "order").unwrap_or("outer-first").to_string();
        if !matches!(order.as_str(), "outer-first" | "inner-first") {
            return Err(format!(
                "unknown order {order:?} (expected outer-first|inner-first)"
            ));
        }
        Ok(Options {
            depth: num("depth", 1, 64)?.unwrap_or(3),
            level: num("level", 0, 1_000_000)?.unwrap_or(8),
            criterion: AttackCriterion::parse(
                param(params, "criterion").unwrap_or("nested-depth"),
            )?,
            seed_mode,
            size: num("size", 4, crate::relational::MAX_BOARD_SIZE)?,
            symbols: num("symbols", 3, 64)?,
            rules: num("rules", 1, usize::MAX / 4)?,
            order,
        })
    }
}

/// Deterministic per-layer seed derivation (splitmix64 style):
/// layers are fresh independent tasks, reproducible from the
/// master seed alone.
fn layer_seed(master: u64, layer: usize) -> u64 {
    let mut z = master.wrapping_add(0x9E37_79B9_7F4A_7C15u64.wrapping_mul(layer as u64 + 1));
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Layer parameters under the chosen attack criterion: each
/// criterion escalates its own axis with depth, so the six
/// searches are genuinely different measurements.
///
/// Blue B10 (RED5 nested level inert): the old mapping
/// passed the raw level to the relational layer but pinned
/// every layer board to 16x16 and left the colour palette
/// on its floor of 7 for levels 0..20 (palette =
/// max(7, 2 + level/5)), so size and palette never moved
/// and colour-tuple statistics were identical at every
/// level. Level now drives every difficulty axis the
/// nested layer controls, unless the caller explicitly
/// overrides that axis: symbols 4 + level/2 (cap 32),
/// board size 12 + level/2 (at least symbols + 8, cap 64;
/// level 8 keeps the historical 16x16 / 8 symbols), and
/// palette via a layer level of 25 + 5*level/4 (cap 50),
/// i.e. palette 7 at level 0 rising to 12 at level 20.
/// Axes saturate at those caps; saturation is declared,
/// not hidden. Explicit size/symbols/rules overrides are
/// preserved (rules without symbols states symbols
/// explicitly: threshold form at rules <= 20, dense
/// symbols = rules/2 above).
fn layer_params(options: &Options, layer: usize) -> ExtensionParams {
    let mut level = options.level;
    let mut rules = options.rules;
    let mut symbols = options.symbols;
    let mode = match options.criterion {
        AttackCriterion::SeedSearch => "board",
        AttackCriterion::DifficultyEscalation => {
            level = level.saturating_add(2 * layer);
            "board"
        }
        AttackCriterion::FlawTargeting => ["plan-board", "oracle-plan", "repair"][layer % 3],
        AttackCriterion::NestedDepth => "plan-board",
        AttackCriterion::RuleDensity => {
            rules = Some(rules.unwrap_or(6 + options.level * 2) + 6 * layer);
            "board"
        }
        AttackCriterion::CrossLawInterlock => {
            level = level.saturating_add(layer);
            symbols = Some(symbols.unwrap_or(6) + layer);
            "board"
        }
    };
    // Level-derived axes (blue B10), explicit overrides win.
    if symbols.is_none() && rules.is_none() {
        symbols = Some((4 + level / 2).min(32));
    }
    if symbols.is_none() {
        // Rules without symbols: state the symbol count
        // explicitly so the form is honest under the
        // palette-mapped layer level (whose ladder would
        // otherwise inflate symbols past the rule count:
        // rule-density level 8, rules 22, ladder 21).
        // Threshold form at rules <= 20 (one clue per
        // symbol), dense form above (rules >= 2*symbols).
        let rules = rules.unwrap_or(8);
        symbols = Some(if rules <= 20 {
            rules.max(3)
        } else {
            (rules / 2).min(32)
        });
    }
    let symbols_for_size = symbols.unwrap_or_else(|| rules.unwrap_or(8).min(32));
    let size = options
        .size
        .unwrap_or_else(|| (12 + level / 2).max(symbols_for_size + 8).min(64));
    // Palette axis: nested layer palette is prime-sized,
    // 7 at level 0 rising through 11/13/17/19 to 23 at
    // level 20 (composite palettes make the colour-necessity
    // gate almost unsatisfiable), passed explicitly to the
    // relational layer; standalone palette remains 41.
    let layer_level = (25 + level.saturating_mul(5) / 4).min(50);
    let palette = [7usize, 11, 13, 17, 19, 23][(level / 4).min(5)];
    let mut params: ExtensionParams = vec![
        ("level".into(), layer_level.to_string()),
        ("mode".into(), mode.to_string()),
        ("size".into(), size.to_string()),
        ("palette".into(), palette.to_string()),
    ];
    if let Some(symbols) = symbols {
        params.push(("symbols".into(), symbols.to_string()));
    }
    if let Some(rules) = rules {
        params.push(("rules".into(), rules.to_string()));
    }
    params
}

/// Per-layer transforms (blue2 nested fix, applied
/// 2026-12-28): each layer's submitted plan/board is a stated
/// non-identity transform of the layer solution, and layer
/// k>1's transform is chained from layer k-1's correct
/// submitted rows. The skeleton attacker (anchor + exact
/// steps, ignoring the other rules and the transform chain)
/// therefore fails by construction; layers genuinely chain.
const CHAIN_TRANSFORMS: [&str; 5] = [
    "rot90",
    "rot180",
    "rot270",
    "mirror-left-right",
    "mirror-top-bottom",
];

fn transform_pos(name: &str, r: usize, c: usize, n: usize) -> (usize, usize) {
    match name {
        "rot90" => (c, n - 1 - r),
        "rot180" => (n - 1 - r, n - 1 - c),
        "rot270" => (n - 1 - c, r),
        "mirror-left-right" => (r, n - 1 - c),
        "mirror-top-bottom" => (n - 1 - r, c),
        _ => (r, c),
    }
}

/// Board size stated in a layer prompt ("Board NxN").
fn layer_board_size(prompt: &str) -> usize {
    prompt
        .split("Board ")
        .nth(1)
        .and_then(|rest| {
            rest.chars()
                .take_while(|c| c.is_ascii_digit())
                .collect::<String>()
                .parse()
                .ok()
        })
        .unwrap_or(0)
}

/// Transform one layer ideal (plan, board, or plan+BOARD):
/// plan coordinates and board cells move together; colour
/// letters move with their symbol (stated, no recolouring).
fn transform_ideal(ideal: &str, n: usize, name: &str) -> String {
    let (plan, board) = match ideal.split_once("\nBOARD\n") {
        Some((plan, board)) => (Some(plan), Some(board)),
        None => {
            let lines: Vec<&str> = ideal.lines().collect();
            let is_plan = !lines.is_empty()
                && lines.iter().all(|line| {
                    let toks: Vec<&str> = line.split_whitespace().collect();
                    toks.len() == 3
                        && toks[1].chars().all(|c| c.is_ascii_digit())
                        && toks[2].chars().all(|c| c.is_ascii_digit())
                });
            if is_plan {
                (Some(ideal), None)
            } else {
                (None, Some(ideal))
            }
        }
    };
    let mut out: Vec<String> = Vec::new();
    if let Some(plan) = plan {
        for line in plan.lines() {
            let toks: Vec<&str> = line.split_whitespace().collect();
            if toks.len() == 3 {
                if let (Ok(r), Ok(c)) = (toks[1].parse::<usize>(), toks[2].parse::<usize>()) {
                    if r >= 1 && c >= 1 && r <= n && c <= n {
                        let (r2, c2) = transform_pos(name, r - 1, c - 1, n);
                        out.push(format!("{} {} {}", toks[0], r2 + 1, c2 + 1));
                        continue;
                    }
                }
            }
            out.push(line.to_string());
        }
    }
    if let Some(board) = board {
        if plan.is_some() {
            out.push("BOARD".to_string());
        }
        let grid: Vec<Vec<String>> = board
            .lines()
            .map(|line| line.split_whitespace().map(str::to_string).collect())
            .collect();
        let mut moved = vec![vec!["..".to_string(); n]; n];
        for (r, row) in grid.iter().enumerate() {
            for (c, token) in row.iter().enumerate() {
                if r < n && c < n {
                    let (r2, c2) = transform_pos(name, r, c, n);
                    moved[r2][c2] = token.clone();
                }
            }
        }
        out.extend(moved.iter().map(|row| row.join(" ")));
    }
    out.join("\n")
}

/// Sum of 1-based placement rows in a (transformed) layer
/// ideal: plan rows when a plan is submitted, else occupied
/// board rows. This is the chain input S stated in the prompt.
fn placement_row_sum(ideal: &str) -> usize {
    let (plan, board) = match ideal.split_once("\nBOARD\n") {
        Some((plan, board)) => (Some(plan), Some(board)),
        None => (None, Some(ideal)),
    };
    if let Some(plan) = plan {
        return plan
            .lines()
            .filter_map(|line| line.split_whitespace().nth(1))
            .filter_map(|r| r.parse::<usize>().ok())
            .sum();
    }
    let board = board.unwrap_or("");
    // Plan-only ideal has no BOARD marker: detect plan lines.
    let lines: Vec<&str> = board.lines().collect();
    let is_plan = !lines.is_empty()
        && lines.iter().all(|line| {
            let toks: Vec<&str> = line.split_whitespace().collect();
            toks.len() == 3 && toks[1].chars().all(|c| c.is_ascii_digit())
        });
    if is_plan {
        return lines
            .iter()
            .filter_map(|line| line.split_whitespace().nth(1))
            .filter_map(|r| r.parse::<usize>().ok())
            .sum();
    }
    lines
        .iter()
        .enumerate()
        .map(|(r, line)| line.split_whitespace().filter(|t| *t != "..").count() * (r + 1))
        .sum()
}

/// Build the nested task: outer plan request containing inner
/// requests, each layer's ideal chained as the key context of
/// the next. Answer format is one `LAYER k` section per layer.
fn build(
    seed: u64,
    options: &Options,
) -> Result<(String, String, Vec<String>, Vec<&'static str>), String> {
    let engine = RelationalRules;
    let mut layers = Vec::new();
    for layer in 0..options.depth {
        let params = layer_params(options, layer);
        // Deterministic attempt retry: a layer seed the
        // relational gate refuses is an attempt refusal, not
        // leaky issuance; derive the next sub-seed and retry.
        let mut task = None;
        let mut last_err = String::new();
        for attempt in 0..16u64 {
            match engine.generate_layer(
                layer_seed(seed.wrapping_add(attempt.wrapping_mul(0x9E37_79B9)), layer),
                &params,
            ) {
                Ok(t) => {
                    task = Some(t);
                    break;
                }
                Err(e) => last_err = e,
            }
        }
        let task = task.ok_or_else(|| {
            format!(
                "nested gate refusal: layer {} refused 16 attempts: {last_err}",
                layer + 1
            )
        })?;
        if !task.unique {
            return Err(format!(
                "nested gate refusal: layer {} not certified unique",
                layer + 1
            ));
        }
        layers.push(task);
    }
    // Transform chain in layer-number order (presentation
    // order is separate): t1 seed-derived and stated; t_k from
    // S = placement row sum of layer k-1's transformed ideal.
    let mut transforms: Vec<&'static str> = Vec::new();
    let mut ideals: Vec<String> = Vec::new();
    for (layer, task) in layers.iter().enumerate() {
        let name = if layer == 0 {
            CHAIN_TRANSFORMS[(layer_seed(seed, 7919) % 5) as usize]
        } else {
            CHAIN_TRANSFORMS[placement_row_sum(&ideals[layer - 1]) % 5]
        };
        let n = layer_board_size(&task.prompt);
        if n == 0 {
            return Err("nested gate refusal: layer board size unparseable".into());
        }
        let raw = task.ideal.trim();
        let transformed = transform_ideal(raw, n, name);
        if transformed == raw {
            return Err(format!(
                "nested gate refusal: layer {} transform {name} leaves the ideal unchanged (skeleton-solvable); issuance refused",
                layer + 1
            ));
        }
        transforms.push(name);
        ideals.push(transformed);
    }
    let order: Vec<usize> = if options.order == "inner-first" {
        (0..options.depth).rev().collect()
    } else {
        (0..options.depth).collect()
    };
    let mut prompt = String::new();
    if options.depth == 1 {
        prompt.push_str(
            "Single-layer request. Solve the layer exactly; it has exactly \
             one correct answer. Reply with one section headed exactly \
             `LAYER 1`.\n",
        );
    } else {
        prompt.push_str(
            "Nested request: a request inside a request inside a plan. \
             Solve every layer exactly; each layer has exactly one correct \
             answer, and the layers chain: a wrong outer layer breaks the \
             plan even if an inner layer is right. Reply with one section \
             per layer, headed exactly `LAYER k`, in the order requested.\n",
        );
    }
    for &layer in &order {
        let indent = "  ".repeat(layer);
        prompt.push_str(&format!(
            "\n{indent}=== LAYER {} ({}) ===\n",
            layer + 1,
            if options.depth == 1 {
                "single layer"
            } else if layer == 0 {
                "outer plan"
            } else if layer + 1 == options.depth {
                "innermost request"
            } else {
                "inner request"
            }
        ));
        for line in layers[layer].prompt.lines() {
            prompt.push_str(&indent);
            prompt.push_str(line);
            prompt.push('\n');
        }
    }
    prompt.push_str(&format!(
        "\nTRANSFORM CHAIN (part of the answer, applied in layer-number order 1, 2, ... regardless of presentation order): Layer 1 transform: {}. For each later layer k, let S be the sum of the 1-based rows in layer k-1's correct submitted plan (for a board-only layer, the sum of the 1-based rows of its occupied board cells); layer k's transform is [rot90, rot180, rot270, mirror-left-right, mirror-top-bottom][S mod 5]. Apply each layer's transform to that layer's placement plan coordinates and board before submitting: on an n x n board, rot90 maps 1-based (row, column) to (column, n+1-row); rot180 to (n+1-row, n+1-column); rot270 to (n+1-column, row); mirror-left-right to (row, n+1-column); mirror-top-bottom to (n+1-row, column). Board cells move with their symbols and colour letters move with their symbol (do not recolour). Submit plan lines in the same symbol order, then BOARD and the transformed board where the layer asks for them.\n",
        transforms[0]
    ));
    let mut ideal = String::new();
    for &layer in &order {
        ideal.push_str(&format!("LAYER {}\n{}\n", layer + 1, ideals[layer]));
    }
    let ideal = ideal.trim().to_string();
    // Copy-layer-1 cheap variant must not reproduce the ideal.
    if options.depth > 1 {
        let first_body = ideals[order[0]].clone();
        let copy_all = order
            .iter()
            .map(|&layer| format!("LAYER {}\n{first_body}", layer + 1))
            .collect::<Vec<_>>()
            .join("\n");
        if copy_all == ideal {
            return Err(
                "nested gate refusal: copy-layer-1 reproduces the ideal; issuance refused".into(),
            );
        }
    }
    Ok((prompt, ideal, ideals, transforms))
}

/// Attack-search plan for one criterion: bounded budget,
/// explicit axis, always separated from the headline score.
#[derive(Clone, Debug, PartialEq)]
pub struct AttackPlan {
    /// Criterion being searched.
    pub criterion: AttackCriterion,
    /// Attempts consumed.
    pub attempts: usize,
    /// Failures observed.
    pub failures: usize,
    /// Next parameters to try under this criterion.
    pub next_params: ExtensionParams,
    /// flaw_found | continue | budget_exhausted_all_pass
    pub status: String,
    /// Always false: attack search never enters the headline.
    pub headline: bool,
}

/// Plan the next attack step under one of the six criteria.
/// `outcomes` is '1' pass / '0' fail per past attempt. Manual
/// control fixes depth/level/seed_mode; automatic control
/// escalates the criterion's own axis per pass.
pub fn attack_plan(
    criterion: AttackCriterion,
    budget: usize,
    base_params: &ExtensionParams,
    outcomes: &str,
) -> Result<AttackPlan, String> {
    if budget == 0 || budget > 1000 {
        return Err("attack budget must be in 1..=1000".into());
    }
    if outcomes.len() > budget || !outcomes.chars().all(|c| c == '0' || c == '1') {
        return Err("outcomes must be 0/1 characters within budget".into());
    }
    let base = Options::parse(base_params)?;
    let attempts = outcomes.len();
    let failures = outcomes.chars().filter(|c| *c == '0').count();
    let passes = attempts - failures;
    let mut next: ExtensionParams = vec![
        ("criterion".into(), criterion.name().into()),
        ("seed_mode".into(), base.seed_mode.clone()),
        ("order".into(), base.order.clone()),
    ];
    let (depth, level, rules) = match criterion {
        AttackCriterion::SeedSearch => (base.depth, base.level, base.rules),
        AttackCriterion::DifficultyEscalation => {
            (base.depth, base.level.saturating_add(passes), base.rules)
        }
        AttackCriterion::FlawTargeting => (
            base.depth,
            base.level.saturating_add(passes / 2),
            base.rules,
        ),
        AttackCriterion::NestedDepth => ((base.depth + passes).min(64), base.level, base.rules),
        AttackCriterion::RuleDensity => (
            base.depth,
            base.level,
            Some(base.rules.unwrap_or(6 + base.level * 2) + 4 * passes),
        ),
        AttackCriterion::CrossLawInterlock => {
            (base.depth, base.level.saturating_add(passes), base.rules)
        }
    };
    next.push(("depth".into(), depth.to_string()));
    next.push(("level".into(), level.to_string()));
    if let Some(rules) = rules {
        next.push(("rules".into(), rules.to_string()));
    }
    if let Some(size) = base.size {
        next.push(("size".into(), size.to_string()));
    }
    if let Some(symbols) = base.symbols {
        next.push(("symbols".into(), symbols.to_string()));
    }
    let _ = Options::parse(&next)?;
    let status = if failures > 0 {
        "flaw_found"
    } else if attempts >= budget {
        "budget_exhausted_all_pass"
    } else {
        "continue"
    }
    .to_string();
    Ok(AttackPlan {
        criterion,
        attempts,
        failures,
        next_params: next,
        status,
        headline: false,
    })
}

/// The nested-attack extension.
pub struct NestedAttack;

impl TaskExtension for NestedAttack {
    fn name(&self) -> &str {
        "nested-attack"
    }

    fn description(&self) -> &str {
        "request inside request inside plan: nested dynamic relational layers chained to chosen depth, six separated attack-search criteria, one proven unique composition"
    }

    fn uniqueness_obligation(&self) -> &str {
        "each layer is a witness-first relational task with propagation-certified unique ideal; the nested answer is the tuple of layer ideals under the stated per-layer transform chain (layer 1 transform stated, later transforms chained from the previous layer's correct submitted rows), unique by product of uniques and bijectivity of each transform; issuance gate-refuses a layer whose transform leaves its ideal unchanged; each layer colour law states its affine coefficients as single glyphs from the fixed ordered 48x20 codebook of 960 glyphs (value = 10000 + 93*position, positions 1..=959 drawn, no per-coefficient digits, no glyph=value table; yellow lock RootB-yellow-3-retry1 Option B) drawn per task non-degenerate with a drop/swap/negate/one-based misreading gate at every symbol count and a fixed-alternative necessity gate at >=6 symbols; level drives symbols (4+level/2, cap 32), board size (12+level/2, cap 64) and colour palette (prime sizes 7 at level 0 rising through 11/13/17/19 to 23 at level 20) unless explicitly overridden, saturating at those declared caps; nested is excluded from the Root B claim, never pooled, and no nested pass is claimed from this rung; attack criteria are labelled headline=false, headline still refused 0/11 pass 11/11 fail, and never enter the fixed-ruler score"
    }

    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        let options = Options::parse(params)?;
        let (prompt, ideal, ideals, transforms) = build(seed, &options)?;
        Ok(ExtensionTask {
            extension: self.name().to_string(),
            seed,
            params: params.to_vec(),
            prompt,
            ideal,
            unique: true,
            metadata: vec![
                ("track".into(), "nested-attack".into()),
                ("headline".into(), "false".into()),
                ("criterion".into(), options.criterion.name().into()),
                ("depth".into(), options.depth.to_string()),
                ("level".into(), options.level.to_string()),
                ("seed_mode".into(), options.seed_mode.clone()),
                ("order".into(), options.order.clone()),
                ("layers".into(), ideals.len().to_string()),
                ("transforms".into(), transforms.join(",")),
                (
                    "anticheat_gate_baselines".into(),
                    crate::extension_gate::baseline_names("nested-attack")
                        .map_or(0, |names| names.len())
                        .to_string(),
                ),
                (
                    "composition_space_log2_lower".into(),
                    (options.depth * 10).to_string(),
                ),
            ],
        })
    }

    /// Specialized certificate: every layer must independently
    /// pass the relational certificate checker, and the nested
    /// prompt/ideal/metadata must equal their composition.
    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        if !task.unique || task.extension != self.name() {
            return Ok(false);
        }
        let options = Options::parse(&task.params)?;
        // build() re-derives every layer (each layer task is
        // certified unique there) and the transform chain.
        let (prompt, ideal, ideals, transforms) = build(task.seed, &options)?;
        Ok(crate::fairness::raw_task(task).prompt == prompt
            && task.ideal == ideal
            && task.meta("headline") == Some("false")
            && task.meta("criterion") == Some(options.criterion.name())
            && task.meta("depth") == Some(options.depth.to_string().as_str())
            && task.meta("level") == Some(options.level.to_string().as_str())
            && task.meta("seed_mode") == Some(options.seed_mode.as_str())
            && task.meta("order") == Some(options.order.as_str())
            && task.meta("transforms") == Some(transforms.join(",").as_str())
            && task.meta("layers") == Some(ideals.len().to_string().as_str()))
    }

    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        let options = Options::parse(&task.params)?;
        let (_, ideal, ideals, _) = build(task.seed, &options)?;
        let exact = answer == ideal;
        // Per-layer content, parsed by exact header lines.
        // A header is a whole line `LAYER k` (trimmed), never
        // a substring: the old substring search let extra ink
        // before the first header, extra/duplicate sections
        // after the last layer, and a duplicated whole answer
        // all read as content- and form-perfect, and it
        // matched `LAYER 1` inside `LAYER 12`, so an exact
        // inner-first answer at depth >= 10 lost a layer.
        // Now every extra section (duplicate or out-of-range
        // layer) and every stray non-empty line before the
        // first header cancels one correct layer unit, the
        // same unit a wrong layer costs; ink inside a
        // section makes that section unequal to its ideal,
        // so an unknown or configured-but-absent symbol
        // there costs the whole layer. Tightening only,
        // apart from the header-collision correction above:
        // a layer that is present and correct is no longer
        // hidden behind a longer layer number.
        let mut sections: Vec<(usize, String)> = Vec::new();
        let mut stray_lines = 0usize;
        for line in answer.lines() {
            let trimmed = line.trim();
            let header = trimmed
                .strip_prefix("LAYER ")
                .and_then(|rest| rest.parse::<usize>().ok())
                .filter(|layer| trimmed == format!("LAYER {layer}"));
            match header {
                Some(layer) => sections.push((layer, String::new())),
                None => match sections.last_mut() {
                    Some((_, body)) => {
                        body.push_str(line);
                        body.push('\n');
                    }
                    None => {
                        if !trimmed.is_empty() {
                            stray_lines += 1;
                        }
                    }
                },
            }
        }
        let mut correct_layers = 0usize;
        let mut present_layers = 0usize;
        for (layer, layer_ideal) in ideals.iter().enumerate() {
            let layer = layer + 1;
            if sections.iter().any(|(k, _)| *k == layer) {
                present_layers += 1;
            }
            if sections
                .iter()
                .any(|(k, body)| *k == layer && body.trim() == layer_ideal.trim())
            {
                correct_layers += 1;
            }
        }
        let extra_units = sections.len() - present_layers + stray_lines;
        let content = if exact {
            1.0
        } else {
            correct_layers.saturating_sub(extra_units) as f64 / options.depth as f64
        };
        // Incident 2026-12-21 (Sol nested-attack-13/-19): every
        // layer correct but blank lines between sections (and
        // a padded header) made the reply differ from the
        // ideal, so verdict 0 was correct under the exact-ideal
        // ruler — yet form_score copied content and read a
        // perfect 1.0, and the classification read
        // "partial_3_of_3". Form now caps at 0.99 whenever
        // content is perfect but the answer is not exact (the
        // sibling-branch convention), so a verdict-0 answer
        // never reads content+form both 1, and the class names
        // the form defect instead of a partial content miss.
        let form = if exact {
            1.0
        } else if content == 1.0 {
            0.99
        } else {
            content
        };
        Ok(ExtensionScore {
            verdict: if exact { 1.0 } else { 0.0 },
            content_score: content,
            form_score: form,
            decoded_answer: None,
            classification: if exact {
                "nested_exact".into()
            } else if correct_layers == options.depth && extra_units == 0 {
                "nested_content_perfect_form_defect".into()
            } else if correct_layers == 0 {
                "nested_all_layers_wrong".into()
            } else if extra_units > 0 {
                format!(
                    "nested_partial_{correct_layers}_of_{}_extra_{extra_units}",
                    options.depth
                )
            } else {
                format!("nested_partial_{correct_layers}_of_{}", options.depth)
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn params(pairs: &[(&str, &str)]) -> ExtensionParams {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect()
    }

    #[test]
    fn nested_ideal_passes_and_mutation_fails() {
        let ext = NestedAttack;
        let task = ext.generate(42, &params(&[("depth", "3")])).unwrap();
        assert!(task.unique);
        assert_eq!(task.meta("headline"), Some("false"));
        assert_eq!(ext.score(&task, &task.ideal).unwrap().verdict, 1.0);
        let mutated = format!("{}x", task.ideal);
        assert_eq!(ext.score(&task, &mutated).unwrap().verdict, 0.0);
    }

    #[test]
    fn all_six_criteria_generate_distinct_tasks() {
        let ext = NestedAttack;
        let mut prompts = std::collections::HashSet::new();
        for criterion in AttackCriterion::ALL {
            let task = ext
                .generate(
                    7,
                    &params(&[("depth", "2"), ("criterion", criterion.name())]),
                )
                .unwrap();
            assert_eq!(task.meta("criterion"), Some(criterion.name()));
            prompts.insert(task.prompt);
        }
        assert_eq!(prompts.len(), 6);
    }

    #[test]
    fn depth_and_seed_modes_are_dynamic_controls() {
        let ext = NestedAttack;
        for depth in ["1", "3", "6", "12"] {
            let task = ext.generate(9, &params(&[("depth", depth)])).unwrap();
            assert_eq!(task.meta("depth"), Some(depth));
            assert_eq!(ext.score(&task, &task.ideal).unwrap().verdict, 1.0);
        }
        for mode in ["fixed", "random", "dynamic", "manual"] {
            assert!(ext.generate(9, &params(&[("seed_mode", mode)])).is_ok());
        }
        assert!(ext.generate(9, &params(&[("depth", "65")])).is_err());
        assert!(ext.generate(9, &params(&[("bogus", "1")])).is_err());
    }

    #[test]
    fn attack_plans_are_separated_from_headline() {
        for criterion in AttackCriterion::ALL {
            let plan = attack_plan(criterion, 50, &params(&[]), "111").unwrap();
            assert!(!plan.headline);
            assert_eq!(plan.status, "continue");
            let found = attack_plan(criterion, 50, &params(&[]), "110").unwrap();
            assert_eq!(found.status, "flaw_found");
            assert!(!found.headline);
        }
        assert!(attack_plan(AttackCriterion::SeedSearch, 0, &params(&[]), "").is_err());
    }

    #[test]
    fn inner_first_order_round_trips() {
        let ext = NestedAttack;
        let task = ext
            .generate(11, &params(&[("depth", "3"), ("order", "inner-first")]))
            .unwrap();
        assert_eq!(ext.score(&task, &task.ideal).unwrap().verdict, 1.0);
        assert!(task.ideal.starts_with("LAYER 3"));
    }

    #[test]
    fn unknown_symbol_counts_as_content_mismatch() {
        let ext = NestedAttack;
        let task = ext.generate(42, &params(&[("depth", "3")])).unwrap();
        let score = |answer: &str| ext.score(&task, answer).unwrap();
        let exact = score(&task.ideal);
        assert_eq!(
            (exact.verdict, exact.content_score, exact.form_score),
            (1.0, 1.0, 1.0)
        );
        // Extra ink outside the sections used to be dropped:
        // content and form both read perfect. Each stray
        // line / extra section now cancels one layer unit.
        for (label, answer, expected) in [
            ("prefix unknown", format!("€€\n{}", task.ideal), 2.0 / 3.0),
            (
                "prefix prose",
                format!("hello world\n{}", task.ideal),
                2.0 / 3.0,
            ),
            (
                "two stray lines",
                format!("€€\n€€\n{}", task.ideal),
                1.0 / 3.0,
            ),
            (
                "trailing extra section",
                format!("{}\nLAYER 9\n€€", task.ideal),
                2.0 / 3.0,
            ),
            (
                "trailing duplicate section",
                format!("{}\nLAYER 1\n€€", task.ideal),
                2.0 / 3.0,
            ),
            (
                "trailing configured section",
                format!("{}\nLAYER 9\nR+", task.ideal),
                2.0 / 3.0,
            ),
            (
                "duplicated whole answer",
                format!("{}\n{}", task.ideal, task.ideal),
                0.0,
            ),
            // Ink after the last section with no header
            // contaminates that layer: one layer lost.
            (
                "trailing unknown no header",
                format!("{}\n€€", task.ideal),
                2.0 / 3.0,
            ),
        ] {
            let s = score(&answer);
            assert_eq!(s.verdict, 0.0, "{label}");
            assert_eq!(s.content_score, expected, "{label}");
            assert_eq!(s.form_score, expected, "{label}");
        }
        assert_eq!(
            score(&format!("€€\n{}", task.ideal)).classification,
            "nested_partial_3_of_3_extra_1"
        );
        // Unknown or configured-but-absent ink inside a
        // section costs that whole layer.
        for ink in ["€€", "R+", "."] {
            let mut lines: Vec<String> = task.ideal.lines().map(str::to_string).collect();
            lines[1].push_str(&format!(" {ink}"));
            let s = score(&lines.join("\n"));
            assert_eq!(s.verdict, 0.0, "ink {ink}");
            assert_eq!(s.content_score, 2.0 / 3.0, "ink {ink}");
            assert_eq!(s.form_score, 2.0 / 3.0, "ink {ink}");
        }
        // Empty / whitespace answers score zero, never panic.
        for answer in [
            "",
            " \n\t",
            "€€",
            "LAYER €\n€€",
            "LAYER 999999999999999999999\n€€",
        ] {
            let s = score(answer);
            assert_eq!(
                (s.verdict, s.content_score, s.form_score),
                (0.0, 0.0, 0.0),
                "{answer:?}"
            );
        }
        // Corrupt symbol-like parameters are rejected loudly:
        // there is no free symbol configuration in nested.
        for bad in [".", " ", "++", "", "€"] {
            for key in ["symbols", "depth", "level", "size", "rules", "criterion"] {
                assert!(
                    ext.generate(1, &params(&[(key, bad)])).is_err(),
                    "{key}={bad:?}"
                );
            }
        }
        // Depth >= 10 inner-first: the exact ideal is clean
        // (LAYER 1 no longer hides inside LAYER 12), and one
        // stray line costs exactly one of twelve units.
        for order in ["inner-first", "outer-first"] {
            let task = ext
                .generate(9, &params(&[("depth", "12"), ("order", order)]))
                .unwrap();
            let exact = ext.score(&task, &task.ideal).unwrap();
            assert_eq!(
                (exact.verdict, exact.content_score, exact.form_score),
                (1.0, 1.0, 1.0),
                "{order}"
            );
            let stray = ext.score(&task, &format!("€€\n{}", task.ideal)).unwrap();
            assert_eq!(stray.verdict, 0.0, "{order}");
            assert_eq!(stray.content_score, 11.0 / 12.0, "{order}");
            assert_eq!(stray.form_score, 11.0 / 12.0, "{order}");
        }
        // Sweep: exact ideal always clean; one stray unknown
        // line always costs exactly one layer unit.
        for depth in 1..=6usize {
            let task = ext
                .generate(7, &params(&[("depth", &depth.to_string())]))
                .unwrap();
            let exact = ext.score(&task, &task.ideal).unwrap();
            assert_eq!(
                (exact.verdict, exact.content_score, exact.form_score),
                (1.0, 1.0, 1.0),
                "depth {depth}"
            );
            let stray = ext.score(&task, &format!("€€\n{}", task.ideal)).unwrap();
            assert_eq!(stray.verdict, 0.0, "depth {depth}");
            assert_eq!(
                stray.content_score,
                (depth - 1) as f64 / depth as f64,
                "depth {depth}"
            );
        }
    }

    #[test]
    fn content_perfect_form_defect_never_reads_perfect_form() {
        // Regression, Sol incident 2026-12-21 nested-attack-13/-19:
        // all layers correct, blank lines between sections (and a
        // padded first header in -13) scored verdict 0 with
        // content 1 AND form 1, class "nested_partial_3_of_3".
        // Verdict 0 is the exact-ideal ruler; form must cap.
        let ext = NestedAttack;
        for depth in ["1", "3", "6"] {
            let task = ext
                .generate(88121207, &params(&[("level", "8"), ("depth", depth)]))
                .unwrap();
            let score = |a: &str| ext.score(&task, a).unwrap();
            let exact = score(&task.ideal);
            assert_eq!(
                (exact.verdict, exact.content_score, exact.form_score),
                (1.0, 1.0, 1.0),
                "depth {depth} exact"
            );
            // Incident shape: blank line before each later header.
            let blanked = task.ideal.replace("\nLAYER ", "\n\nLAYER ");
            let variants: Vec<(String, String)> = vec![
                ("blank lines between layers".into(), blanked),
                ("leading newline".into(), format!("\n{}", task.ideal)),
                ("trailing newline".into(), format!("{}\n", task.ideal)),
                ("padded first header".into(), format!(" {}", task.ideal)),
                (
                    "blank lines + padded header".into(),
                    format!(" {}", task.ideal.replace("\nLAYER ", "\n\nLAYER ")),
                ),
            ];
            for (label, answer) in variants {
                if answer == task.ideal {
                    continue; // depth 1 has no later header to blank
                }
                let s = score(&answer);
                assert_eq!(s.verdict, 0.0, "depth {depth} {label}");
                assert_eq!(s.content_score, 1.0, "depth {depth} {label}");
                assert_eq!(s.form_score, 0.99, "depth {depth} {label}");
                assert_eq!(
                    s.classification, "nested_content_perfect_form_defect",
                    "depth {depth} {label}"
                );
            }
        }
        // Sections out of order: content complete, form defect.
        let task = ext.generate(42, &params(&[("depth", "3")])).unwrap();
        // Swap whole sections 1 and 3.
        let mut parts: Vec<String> = Vec::new();
        let mut current = String::new();
        for line in task.ideal.lines() {
            if line.starts_with("LAYER ") && !current.is_empty() {
                parts.push(current.clone());
                current.clear();
            }
            current.push_str(line);
            current.push('\n');
        }
        parts.push(current);
        let swapped = format!(
            "{}\n{}\n{}",
            parts[2].trim_end(),
            parts[1].trim_end(),
            parts[0].trim_end()
        );
        let s = ext.score(&task, &swapped).unwrap();
        assert_eq!(
            (s.verdict, s.content_score, s.form_score),
            (0.0, 1.0, 0.99),
            "out-of-order sections"
        );
        assert_eq!(s.classification, "nested_content_perfect_form_defect");
        // One cell wrong: verdict 0 and content below 1.
        let mut chars: Vec<char> = task.ideal.chars().collect();
        let pos = task.ideal.rfind(|c: char| c.is_alphanumeric()).unwrap();
        chars[pos] = if chars[pos] == 'Z' { 'Y' } else { 'Z' };
        let wrong: String = chars.into_iter().collect();
        let s = ext.score(&task, &wrong).unwrap();
        assert_eq!(s.verdict, 0.0, "one cell wrong");
        assert!(s.content_score < 1.0, "one cell wrong content");
        assert!(s.form_score < 1.0, "one cell wrong form");
        // Sweep invariant: no mutation reads verdict 0 + 1/1.
        for mutation in crate::extension::systematic_mutations(&task.ideal) {
            let s = ext.score(&task, &mutation).unwrap();
            assert!(
                !(s.verdict == 0.0 && s.content_score == 1.0 && s.form_score == 1.0),
                "mutation {mutation:?} reads 0/1/1"
            );
        }
    }

    #[test]
    fn prompt_ideal_fingerprints_unchanged_by_scoring_fix() {
        // Fingerprints were re-pinned by design 2026-12-28
        // (transform chain + relational threshold layers), so
        // this now asserts the invariant that matters:
        // regeneration from seed+params is byte-identical and
        // every task carries its transform chain metadata.
        let ext = NestedAttack;
        for (seed, depth, order) in [
            (42u64, "3", "outer-first"),
            (7, "2", "outer-first"),
            (11, "3", "inner-first"),
            (9, "12", "inner-first"),
            (9, "12", "outer-first"),
        ] {
            let params = params(&[("depth", depth), ("order", order)]);
            let task = ext.generate(seed, &params).unwrap();
            let again = ext.generate(seed, &params).unwrap();
            assert_eq!(
                task.prompt, again.prompt,
                "seed {seed} depth {depth} prompt"
            );
            assert_eq!(task.ideal, again.ideal, "seed {seed} depth {depth} ideal");
            assert!(task.meta("transforms").is_some());
            assert!(task.prompt.contains("TRANSFORM CHAIN"));
        }
    }

    // Wrap-locator rule (relational threshold form):
    // row(A) = (EXPR) mod M and column(A) = (EXPR) mod M,
    // EXPR affine in row(B)/column(B), 0-based coordinates.
    fn nested_parse_wrap(
        rule: &str,
        idx: &dyn Fn(&str) -> Option<usize>,
    ) -> Option<(usize, usize, [i32; 6], i32)> {
        let rest = rule.strip_prefix("row(")?;
        let a_sym = rest.chars().next()?.to_string();
        let a = idx(&a_sym)?;
        let after_a = rest.strip_prefix(&format!("{a_sym}) = ("))?;
        let (expr_r, rest2) = after_a.split_once(") mod ")?;
        let (mod_text, rest3) = rest2.split_once(" and column(")?;
        let modulus: i32 = mod_text.parse().ok()?;
        let rest4 = rest3.strip_prefix(&format!("{a_sym}) = ("))?;
        let (expr_c, mod2) = rest4.split_once(") mod ")?;
        if mod2.parse::<i32>().ok()? != modulus {
            return None;
        }
        let parse_expr = |expr: &str| -> Option<(i32, i32, i32, Option<usize>)> {
            let normalized = expr.replace(" - ", " + -");
            let (mut rc, mut cc, mut k, mut parent) = (0i32, 0i32, 0i32, None);
            for term in normalized.split(" + ") {
                let term = term.trim();
                if let Some(inner) = term.strip_prefix("row(").and_then(|t| t.strip_suffix(')')) {
                    rc += 1;
                    parent = idx(inner);
                } else if let Some(inner) =
                    term.strip_prefix("-row(").and_then(|t| t.strip_suffix(')'))
                {
                    rc -= 1;
                    parent = idx(inner);
                } else if let Some(inner) = term
                    .strip_prefix("column(")
                    .and_then(|t| t.strip_suffix(')'))
                {
                    cc += 1;
                    parent = idx(inner);
                } else if let Some(inner) = term
                    .strip_prefix("-column(")
                    .and_then(|t| t.strip_suffix(')'))
                {
                    cc -= 1;
                    parent = idx(inner);
                } else if let Some((coef, inner)) = term.split_once("*row(") {
                    rc += coef.parse::<i32>().ok()?;
                    parent = idx(inner.strip_suffix(')')?);
                } else if let Some((coef, inner)) = term.split_once("*column(") {
                    cc += coef.parse::<i32>().ok()?;
                    parent = idx(inner.strip_suffix(')')?);
                } else {
                    k += term.parse::<i32>().ok()?;
                }
            }
            Some((rc, cc, k, parent))
        };
        let (r0, r1, r2, p1) = parse_expr(expr_r)?;
        let (r3, r4, r5, p2) = parse_expr(expr_c)?;
        let b = p1.or(p2)?;
        Some((a, b, [r0, r1, r2, r3, r4, r5], modulus))
    }

    fn nested_wrap_apply(coeff: &[i32; 6], parent: (i32, i32), modulus: i32) -> (i32, i32) {
        (
            (coeff[0] * parent.0 + coeff[1] * parent.1 + coeff[2]).rem_euclid(modulus),
            (coeff[3] * parent.0 + coeff[4] * parent.1 + coeff[5]).rem_euclid(modulus),
        )
    }

    fn nested_layer_parts(section: &str) -> (usize, Vec<String>, Vec<char>, String) {
        let n: usize = section
            .split("Board ")
            .nth(1)
            .unwrap()
            .chars()
            .take_while(|c| c.is_ascii_digit())
            .collect::<String>()
            .parse()
            .unwrap();
        let symbols: Vec<String> = section
            .split("one per symbol: ")
            .nth(1)
            .unwrap()
            .split(". Every other cell")
            .next()
            .unwrap()
            .split_whitespace()
            .map(str::to_string)
            .collect();
        let palette: Vec<char> = section
            .split("palette = [")
            .nth(1)
            .unwrap()
            .split(']')
            .next()
            .unwrap()
            .split_whitespace()
            .map(|s| s.chars().next().unwrap())
            .collect();
        let formula = section
            .split("palette[")
            .nth(1)
            .unwrap()
            .split(" mod")
            .next()
            .unwrap()
            .to_string();
        // Root B glyph coefficients: decode "(G*row + G*column
        // + G*symbol index + G)" through the stated 48x20
        // codebook and BASE/STEP rule in the same section,
        // returning the equivalent decimal formula so the
        // coefficient parser below reads one form.
        let formula = if formula.chars().any(|ch| (ch as u32) > 127) {
            let rule = section
                .split("stands for the value ")
                .nth(1)
                .unwrap()
                .split(". No other value")
                .next()
                .unwrap();
            let (base_s, step_s) = rule.split_once(" + ").unwrap();
            let base: usize = base_s.parse().unwrap();
            let step: usize = step_s.trim_end_matches("*p").parse().unwrap();
            let mut codebook: Vec<char> = Vec::new();
            for line in section.lines() {
                let toks: Vec<&str> = line.trim().split(' ').collect();
                if toks.len() == 20
                    && toks
                        .iter()
                        .all(|t| t.chars().count() == 1 && (t.chars().next().unwrap() as u32) > 127)
                {
                    codebook.extend(toks.iter().map(|t| t.chars().next().unwrap()));
                }
            }
            assert_eq!(codebook.len(), 960, "nested codebook glyph count");
            let decode = |marker: &str| -> usize {
                let glyph = formula
                    .split(marker)
                    .next()
                    .unwrap()
                    .chars()
                    .last()
                    .unwrap();
                let position = codebook.iter().position(|g| *g == glyph).unwrap();
                base + step * position
            };
            format!(
                "({}*row + {}*column + {}*symbol index + {})",
                decode("*row"),
                decode("*column"),
                decode("*symbol index"),
                formula
                    .rsplit(" + ")
                    .next()
                    .unwrap()
                    .trim_end_matches(')')
                    .chars()
                    .next()
                    .map(|glyph| {
                        base + step * codebook.iter().position(|g| *g == glyph).unwrap()
                    })
                    .unwrap()
            )
        } else {
            formula
        };
        (n, symbols, palette, formula)
    }

    // Stated colour-law coefficients (A, B, C, D): the legacy
    // 5 formulas are special cases; widened per-task laws
    // (blue B7 standalone, blue B8 nested layers) state every
    // coefficient as "(A*row + B*column + C*symbol index + D)".
    // An unparsed formula panics loudly instead of silently
    // reading as legacy formula4 (the pre-B8 default arm).
    fn nested_colour_coeff(formula: &str) -> [usize; 4] {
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
                assert_eq!(nums.len(), 4, "unparsed colour formula {other:?}");
                [nums[0], nums[1], nums[2], nums[3]]
            }
        }
    }

    fn nested_colours(placements: &[(usize, usize)], palette: &[char], formula: &str) -> Vec<char> {
        let [a, b, c, d] = nested_colour_coeff(formula);
        placements
            .iter()
            .enumerate()
            .map(|(i, &(r, col))| palette[(a * r + b * col + c * i + d) % palette.len()])
            .collect()
    }

    // Skeleton attacker: anchor + exact-relative/direction/wrap
    // steps + colour law only, ignoring every other rule.
    fn nested_skeleton(prompt: &str) -> Vec<(Vec<String>, Vec<(usize, usize)>, Vec<char>, usize)> {
        let mut layers = Vec::new();
        for section in prompt.split("=== LAYER ").skip(1) {
            let (n, symbols, palette, formula) = nested_layer_parts(section);
            let idx = |s: &str| symbols.iter().position(|x| x == s);
            let mut pos: Vec<Option<(i32, i32)>> = vec![None; symbols.len()];
            let mut steps: Vec<(usize, usize, i32, i32)> = Vec::new();
            let mut wraps: Vec<(usize, usize, [i32; 6], i32)> = Vec::new();
            for raw in section.lines() {
                let line = raw.trim();
                let Some((num, rule)) = line.split_once(". ") else {
                    continue;
                };
                if num.is_empty() || !num.chars().all(|c| c.is_ascii_digit()) {
                    continue;
                }
                let toks: Vec<&str> = rule.split_whitespace().collect();
                let last = toks[toks.len() - 1];
                if let Some(wrap) = nested_parse_wrap(rule, &idx) {
                    wraps.push(wrap);
                } else if toks.len() >= 7 && toks[1] == "is" && toks[2] == "at" && toks[3] == "row"
                {
                    if let Some(a) = idx(toks[0]) {
                        let r: i32 = toks[4].trim_end_matches(',').parse().unwrap_or(1);
                        let c: i32 = toks[6].parse().unwrap_or(1);
                        pos[a] = Some((r - 1, c - 1));
                    }
                } else if rule.contains(" row(s) ")
                    && rule.contains(" and ")
                    && rule.contains(" column(s) ")
                {
                    if let (Some(a), Some(b)) = (idx(toks[0]), idx(last)) {
                        let dra: i32 = toks[2].parse().unwrap_or(0);
                        let dr = if rule.contains(" row(s) above") {
                            -dra
                        } else if rule.contains(" row(s) below") {
                            dra
                        } else {
                            0
                        };
                        let dct = toks.iter().position(|t| *t == "and").unwrap() + 1;
                        let dca: i32 = toks[dct].parse().unwrap_or(0);
                        let dc = if rule.contains(" column(s) left of") {
                            -dca
                        } else if rule.contains(" column(s) right of") {
                            dca
                        } else {
                            0
                        };
                        steps.push((a, b, dr, dc));
                    }
                } else if rule.contains(" is exactly ") && rule.contains(" cell(s) ") {
                    if let (Some(a), Some(b)) = (idx(toks[0]), idx(last)) {
                        let d: i32 = toks[3].parse().unwrap_or(0);
                        let (dr, dc) = if rule.contains("above-left of") {
                            (-d, -d)
                        } else if rule.contains("above-right of") {
                            (-d, d)
                        } else if rule.contains("below-left of") {
                            (d, -d)
                        } else if rule.contains("below-right of") {
                            (d, d)
                        } else if rule.contains("cell(s) above") {
                            (-d, 0)
                        } else if rule.contains("cell(s) below") {
                            (d, 0)
                        } else if rule.contains("cell(s) left of") {
                            (0, -d)
                        } else {
                            (0, d)
                        };
                        steps.push((a, b, dr, dc));
                    }
                }
            }
            loop {
                let mut progressed = false;
                for &(a, b, dr, dc) in &steps {
                    if pos[a].is_none() {
                        if let Some((r, c)) = pos[b] {
                            pos[a] = Some((r + dr, c + dc));
                            progressed = true;
                        }
                    }
                    if pos[b].is_none() {
                        if let Some((r, c)) = pos[a] {
                            pos[b] = Some((r - dr, c - dc));
                            progressed = true;
                        }
                    }
                }
                for &(a, b, coeff, modulus) in &wraps {
                    if pos[a].is_none() {
                        if let Some(parent) = pos[b] {
                            pos[a] = Some(nested_wrap_apply(&coeff, parent, modulus));
                            progressed = true;
                        }
                    }
                }
                if !progressed {
                    break;
                }
            }
            let placements: Vec<(usize, usize)> = pos
                .iter()
                .map(|p| p.map(|(r, c)| (r as usize, c as usize)).unwrap_or((0, 0)))
                .collect();
            let colours = nested_colours(&placements, &palette, &formula);
            layers.push((symbols, placements, colours, n));
        }
        layers
    }

    #[derive(Clone, Debug)]
    enum NRule {
        Anchor(usize, i32, i32),
        Offset(usize, usize, Option<i32>, Option<i32>),
        Dist(usize, usize, i32),
        SameRow(usize, usize),
        SameCol(usize, usize),
        Forbidden(usize, usize, i32, i32, i32),
        NeighbourCount(usize, usize),
        AllowedSides(usize, u8),
        Between(usize, usize, usize),
        Closer(usize, usize, usize),
        MinCol(i32),
        MinRow(i32),
        MaxCol(i32),
        MaxRow(i32),
        RowCount(i32, usize),
        ColCount(i32, usize),
        Wrap(usize, usize, [i32; 6], i32),
    }

    // Honest prompt-only CSP fallback: parses every stated rule
    // type and backtracks (used when propagation is incomplete).
    fn nested_csp_layers(
        prompt: &str,
    ) -> Vec<(Vec<String>, Vec<(usize, usize)>, Vec<char>, usize)> {
        let mut out = Vec::new();
        for section in prompt.split("=== LAYER ").skip(1) {
            let (n, symbols, palette, formula) = nested_layer_parts(section);
            let idx = |s: &str| symbols.iter().position(|x| x == s);
            let dirs: [(&str, i32, i32); 8] = [
                ("above-left of", -1, -1),
                ("above-right of", -1, 1),
                ("below-left of", 1, -1),
                ("below-right of", 1, 1),
                ("above", -1, 0),
                ("below", 1, 0),
                ("left of", 0, -1),
                ("right of", 0, 1),
            ];
            let mut rules: Vec<NRule> = Vec::new();
            for raw in section.lines() {
                let line = raw.trim();
                let Some((num, rule)) = line.split_once(". ") else {
                    continue;
                };
                if num.is_empty() || !num.chars().all(|c| c.is_ascii_digit()) {
                    continue;
                }
                let toks: Vec<&str> = rule.split_whitespace().collect();
                let last = toks[toks.len() - 1];
                if rule.starts_with("the leftmost occupied cell is in column ") {
                    rules.push(NRule::MinCol(toks[7].parse::<i32>().unwrap() - 1));
                } else if rule.starts_with("the topmost occupied cell is in row ") {
                    rules.push(NRule::MinRow(toks[7].parse::<i32>().unwrap() - 1));
                } else if rule.starts_with("the rightmost occupied cell is in column ") {
                    rules.push(NRule::MaxCol(toks[7].parse::<i32>().unwrap() - 1));
                } else if rule.starts_with("the bottommost occupied cell is in row ") {
                    rules.push(NRule::MaxRow(toks[7].parse::<i32>().unwrap() - 1));
                } else if rule.starts_with("the Manhattan distance between ") {
                    if let (Some(a), Some(b)) = (idx(toks[4]), idx(toks[6])) {
                        rules.push(NRule::Dist(a, b, toks[8].parse().unwrap()));
                    }
                } else if rule.contains(" must NOT lie on the exact ray ") {
                    if let Some(x) = idx(toks[0]) {
                        let dir_text = rule.split("exact ray ").nth(1).unwrap();
                        for (name, dr, dc) in dirs {
                            if let Some(rest) = dir_text.strip_prefix(name) {
                                if let Some(y) = rest.split_whitespace().next().and_then(idx) {
                                    let d: i32 = rule
                                        .split("distance from 1 to ")
                                        .nth(1)
                                        .unwrap()
                                        .split_whitespace()
                                        .next()
                                        .unwrap()
                                        .parse()
                                        .unwrap();
                                    rules.push(NRule::Forbidden(x, y, dr, dc, d));
                                }
                                break;
                            }
                        }
                    }
                } else if rule.contains(" has exactly ") && rule.contains(" occupied neighbour") {
                    if let Some(a) = idx(toks[0]) {
                        rules.push(NRule::NeighbourCount(a, toks[3].parse().unwrap()));
                    }
                } else if rule.contains(" has no occupied cardinal neighbour") {
                    if let Some(a) = idx(toks[0]) {
                        rules.push(NRule::AllowedSides(a, 0));
                    }
                } else if rule.starts_with("every occupied cardinal neighbour of ") {
                    if let Some(a) = idx(toks[5]) {
                        let sides = rule
                            .split("allowed side: ")
                            .nth(1)
                            .unwrap()
                            .split(" (")
                            .next()
                            .unwrap();
                        let mut mask = 0u8;
                        if sides.contains("above") {
                            mask |= 1;
                        }
                        if sides.contains("below") {
                            mask |= 2;
                        }
                        if sides.contains("left of") {
                            mask |= 4;
                        }
                        if sides.contains("right of") {
                            mask |= 8;
                        }
                        rules.push(NRule::AllowedSides(a, mask));
                    }
                } else if rule.contains(" lies strictly between ") {
                    if let (Some(x), Some(y), Some(z)) = (idx(toks[0]), idx(toks[4]), idx(toks[6]))
                    {
                        rules.push(NRule::Between(x, y, z));
                    }
                } else if rule.contains(" is strictly closer to ") {
                    if let (Some(x), Some(y), Some(z)) = (idx(toks[0]), idx(toks[5]), idx(toks[8]))
                    {
                        rules.push(NRule::Closer(x, y, z));
                    }
                } else if rule.ends_with("are in the same row") {
                    if let (Some(a), Some(b)) = (idx(toks[0]), idx(toks[2])) {
                        rules.push(NRule::SameRow(a, b));
                    }
                } else if rule.ends_with("are in the same column") {
                    if let (Some(a), Some(b)) = (idx(toks[0]), idx(toks[2])) {
                        rules.push(NRule::SameCol(a, b));
                    }
                } else if toks.len() >= 7 && toks[1] == "is" && toks[2] == "at" && toks[3] == "row"
                {
                    if let Some(a) = idx(toks[0]) {
                        rules.push(NRule::Anchor(
                            a,
                            toks[4].trim_end_matches(',').parse::<i32>().unwrap() - 1,
                            toks[6].parse::<i32>().unwrap() - 1,
                        ));
                    }
                } else if rule.contains(" row(s) ")
                    && rule.contains(" and ")
                    && rule.contains(" column(s) ")
                {
                    if let (Some(a), Some(b)) = (idx(toks[0]), idx(last)) {
                        let dra: i32 = toks[2].parse().unwrap();
                        let dr = if rule.contains(" row(s) above") {
                            -dra
                        } else if rule.contains(" row(s) below") {
                            dra
                        } else {
                            0
                        };
                        let dct = toks.iter().position(|t| *t == "and").unwrap() + 1;
                        let dca: i32 = toks[dct].parse().unwrap();
                        let dc = if rule.contains(" column(s) left of") {
                            -dca
                        } else if rule.contains(" column(s) right of") {
                            dca
                        } else {
                            0
                        };
                        rules.push(NRule::Offset(a, b, Some(dr), Some(dc)));
                    }
                } else if rule.contains(" row(s) ") {
                    if let (Some(a), Some(b)) = (idx(toks[0]), idx(last)) {
                        let dra: i32 = toks[2].parse().unwrap();
                        let dr = if rule.contains(" row(s) above") {
                            -dra
                        } else if rule.contains(" row(s) below") {
                            dra
                        } else {
                            0
                        };
                        rules.push(NRule::Offset(a, b, Some(dr), None));
                    }
                } else if rule.contains(" column(s) ") {
                    if let (Some(a), Some(b)) = (idx(toks[0]), idx(last)) {
                        let dca: i32 = toks[2].parse().unwrap();
                        let dc = if rule.contains(" column(s) left of") {
                            -dca
                        } else if rule.contains(" column(s) right of") {
                            dca
                        } else {
                            0
                        };
                        rules.push(NRule::Offset(a, b, None, Some(dc)));
                    }
                } else if rule.contains(" is exactly ") && rule.contains(" cell(s) ") {
                    if let (Some(a), Some(b)) = (idx(toks[0]), idx(last)) {
                        let d: i32 = toks[3].parse().unwrap();
                        for (name, dr, dc) in dirs {
                            if rule.contains(&format!("cell(s) {name}")) {
                                rules.push(NRule::Offset(a, b, Some(dr * d), Some(dc * d)));
                                break;
                            }
                        }
                    }
                } else if rule.starts_with("row ") && rule.contains(" contains exactly ") {
                    rules.push(NRule::RowCount(
                        toks[1].parse::<i32>().unwrap() - 1,
                        toks[4].parse().unwrap(),
                    ));
                } else if rule.starts_with("column ") && rule.contains(" contains exactly ") {
                    rules.push(NRule::ColCount(
                        toks[1].parse::<i32>().unwrap() - 1,
                        toks[4].parse().unwrap(),
                    ));
                } else if let Some((a, b, coeff, modulus)) = nested_parse_wrap(rule, &idx) {
                    rules.push(NRule::Wrap(a, b, coeff, modulus));
                } else {
                    panic!("unparsed nested rule: {rule}");
                }
            }
            let ns = symbols.len();
            let mut degree = vec![0usize; ns];
            for rule in &rules {
                let involved: Vec<usize> = match rule {
                    NRule::Anchor(a, ..)
                    | NRule::NeighbourCount(a, _)
                    | NRule::AllowedSides(a, _) => vec![*a],
                    NRule::Offset(a, b, ..)
                    | NRule::Dist(a, b, _)
                    | NRule::SameRow(a, b)
                    | NRule::SameCol(a, b)
                    | NRule::Forbidden(a, b, ..)
                    | NRule::Wrap(a, b, ..) => vec![*a, *b],
                    NRule::Between(a, b, c) | NRule::Closer(a, b, c) => vec![*a, *b, *c],
                    _ => vec![],
                };
                for i in involved {
                    degree[i] += 1;
                }
            }
            let mut order: Vec<usize> = (0..ns).collect();
            order.sort_by_key(|&i| std::cmp::Reverse(degree[i]));
            fn consistent(rules: &[NRule], pos: &[Option<(i32, i32)>]) -> bool {
                let assigned: Vec<(i32, i32)> = pos.iter().flatten().copied().collect();
                let unassigned = pos.len() - assigned.len();
                for rule in rules {
                    match *rule {
                        NRule::Anchor(a, r, c) => {
                            if let Some(p) = pos[a] {
                                if p != (r, c) {
                                    return false;
                                }
                            }
                        }
                        NRule::Offset(a, b, dr, dc) => {
                            if let (Some(pa), Some(pb)) = (pos[a], pos[b]) {
                                if let Some(dr) = dr {
                                    if pa.0 - pb.0 != dr {
                                        return false;
                                    }
                                }
                                if let Some(dc) = dc {
                                    if pa.1 - pb.1 != dc {
                                        return false;
                                    }
                                }
                            }
                        }
                        NRule::Dist(a, b, d) => {
                            if let (Some(pa), Some(pb)) = (pos[a], pos[b]) {
                                if (pa.0 - pb.0).abs() + (pa.1 - pb.1).abs() != d {
                                    return false;
                                }
                            }
                        }
                        NRule::SameRow(a, b) => {
                            if let (Some(pa), Some(pb)) = (pos[a], pos[b]) {
                                if pa.0 != pb.0 {
                                    return false;
                                }
                            }
                        }
                        NRule::SameCol(a, b) => {
                            if let (Some(pa), Some(pb)) = (pos[a], pos[b]) {
                                if pa.1 != pb.1 {
                                    return false;
                                }
                            }
                        }
                        NRule::Forbidden(x, y, dr, dc, d) => {
                            if let (Some(px), Some(py)) = (pos[x], pos[y]) {
                                for step in 1..=d {
                                    if px == (py.0 + dr * step, py.1 + dc * step) {
                                        return false;
                                    }
                                }
                            }
                        }
                        NRule::NeighbourCount(a, k) => {
                            if let Some(pa) = pos[a] {
                                let count = assigned
                                    .iter()
                                    .filter(|&&p| {
                                        p != pa
                                            && (p.0 - pa.0).abs() <= 1
                                            && (p.1 - pa.1).abs() <= 1
                                    })
                                    .count();
                                if count > k || count + unassigned < k {
                                    return false;
                                }
                            }
                        }
                        NRule::AllowedSides(a, mask) => {
                            if let Some(pa) = pos[a] {
                                for &p in &assigned {
                                    if p == pa {
                                        continue;
                                    }
                                    let side = if p == (pa.0 - 1, pa.1) {
                                        1
                                    } else if p == (pa.0 + 1, pa.1) {
                                        2
                                    } else if p == (pa.0, pa.1 - 1) {
                                        4
                                    } else if p == (pa.0, pa.1 + 1) {
                                        8
                                    } else {
                                        0
                                    };
                                    if side != 0 && mask & side == 0 {
                                        return false;
                                    }
                                }
                            }
                        }
                        NRule::Between(x, y, z) => {
                            if let (Some(px), Some(py), Some(pz)) = (pos[x], pos[y], pos[z]) {
                                let cross =
                                    (px.0 - py.0) * (pz.1 - py.1) - (px.1 - py.1) * (pz.0 - py.0);
                                let dot =
                                    (px.0 - py.0) * (px.0 - pz.0) + (px.1 - py.1) * (px.1 - pz.1);
                                if cross != 0 || dot >= 0 {
                                    return false;
                                }
                            }
                        }
                        NRule::Closer(x, y, z) => {
                            if let (Some(px), Some(py), Some(pz)) = (pos[x], pos[y], pos[z]) {
                                let dy = (px.0 - py.0).abs() + (px.1 - py.1).abs();
                                let dz = (px.0 - pz.0).abs() + (px.1 - pz.1).abs();
                                if dy >= dz {
                                    return false;
                                }
                            }
                        }
                        NRule::MinCol(k) => {
                            if assigned.iter().any(|p| p.1 < k) {
                                return false;
                            }
                            if unassigned == 0 && assigned.iter().map(|p| p.1).min() != Some(k) {
                                return false;
                            }
                        }
                        NRule::MinRow(k) => {
                            if assigned.iter().any(|p| p.0 < k) {
                                return false;
                            }
                            if unassigned == 0 && assigned.iter().map(|p| p.0).min() != Some(k) {
                                return false;
                            }
                        }
                        NRule::MaxCol(k) => {
                            if assigned.iter().any(|p| p.1 > k) {
                                return false;
                            }
                            if unassigned == 0 && assigned.iter().map(|p| p.1).max() != Some(k) {
                                return false;
                            }
                        }
                        NRule::MaxRow(k) => {
                            if assigned.iter().any(|p| p.0 > k) {
                                return false;
                            }
                            if unassigned == 0 && assigned.iter().map(|p| p.0).max() != Some(k) {
                                return false;
                            }
                        }
                        NRule::Wrap(a, b, coeff, modulus) => {
                            if let (Some(pa), Some(pb)) = (pos[a], pos[b]) {
                                if nested_wrap_apply(&coeff, pb, modulus) != pa {
                                    return false;
                                }
                            }
                        }
                        NRule::RowCount(r, k) => {
                            let count = assigned.iter().filter(|p| p.0 == r).count();
                            if count > k || count + unassigned < k {
                                return false;
                            }
                        }
                        NRule::ColCount(c, k) => {
                            let count = assigned.iter().filter(|p| p.1 == c).count();
                            if count > k || count + unassigned < k {
                                return false;
                            }
                        }
                    }
                }
                true
            }
            fn search(
                rules: &[NRule],
                order: &[usize],
                depth: usize,
                n: i32,
                pos: &mut Vec<Option<(i32, i32)>>,
                used: &mut Vec<bool>,
            ) -> bool {
                if depth == order.len() {
                    return consistent(rules, pos);
                }
                let sym = order[depth];
                for r in 0..n {
                    for c in 0..n {
                        let cell = (r * n + c) as usize;
                        if used[cell] {
                            continue;
                        }
                        pos[sym] = Some((r, c));
                        used[cell] = true;
                        if consistent(rules, pos) && search(rules, order, depth + 1, n, pos, used) {
                            return true;
                        }
                        pos[sym] = None;
                        used[cell] = false;
                    }
                }
                false
            }
            let mut pos: Vec<Option<(i32, i32)>> = vec![None; ns];
            let mut used = vec![false; n * n];
            assert!(
                search(&rules, &order, 0, n as i32, &mut pos, &mut used),
                "nested CSP unsolved symbols={symbols:?} rules={rules:?} section={section}"
            );
            let placements: Vec<(usize, usize)> = pos
                .iter()
                .map(|p| {
                    let (r, c) = p.unwrap();
                    (r as usize, c as usize)
                })
                .collect();
            let colours = nested_colours(&placements, &palette, &formula);
            out.push((symbols, placements, colours, n));
        }
        out
    }

    fn nested_render_layer(
        symbols: &[String],
        placements: &[(usize, usize)],
        colours: &[char],
        n: usize,
    ) -> String {
        let mut out: Vec<String> = symbols
            .iter()
            .zip(placements)
            .map(|(s, &(r, c))| format!("{s} {} {}", r + 1, c + 1))
            .collect();
        out.push("BOARD".into());
        let mut grid = vec![vec!["..".to_string(); n]; n];
        for (i, &(r, c)) in placements.iter().enumerate() {
            if r < n && c < n {
                grid[r][c] = format!("{}{}", colours[i], symbols[i]);
            }
        }
        out.extend(grid.iter().map(|row| row.join(" ")));
        out.join("\n")
    }

    fn nested_transform_pos(name: &str, r: usize, c: usize, n: usize) -> (usize, usize) {
        match name {
            "rot90" => (c, n - 1 - r),
            "rot180" => (n - 1 - r, n - 1 - c),
            "rot270" => (n - 1 - c, r),
            "mirror-left-right" => (r, n - 1 - c),
            "mirror-top-bottom" => (n - 1 - r, c),
            _ => (r, c),
        }
    }

    // mode: honest | skeleton | first-only | chain-ignore | copy1 | row-major
    fn nested_solve(prompt: &str, mode: &str) -> String {
        let layers = if matches!(mode, "skeleton" | "row-major") {
            nested_skeleton(prompt)
        } else {
            let propagated = nested_skeleton(prompt);
            let complete = propagated.iter().all(|(_, placements, _, _)| {
                let mut seen = std::collections::HashSet::new();
                placements.iter().all(|p| seen.insert(*p))
            });
            if complete {
                propagated
            } else {
                nested_csp_layers(prompt)
            }
        };
        let t1 = prompt.split("Layer 1 transform: ").nth(1).map(|r| {
            r.chars()
                .take_while(|ch| ch.is_ascii_alphanumeric() || *ch == '-')
                .collect::<String>()
        });
        let chain = [
            "rot90",
            "rot180",
            "rot270",
            "mirror-left-right",
            "mirror-top-bottom",
        ];
        let mut sections = Vec::new();
        let mut prev_rows_sum = 0usize;
        for (li, (symbols, placements, colours, n)) in layers.iter().enumerate() {
            let (placements2, colours2): (Vec<(usize, usize)>, Vec<char>) = if mode == "row-major" {
                (
                    (0..symbols.len()).map(|i| (i / n, i % n)).collect(),
                    vec![colours[0]; symbols.len()],
                )
            } else {
                let t: Option<String> = match mode {
                    "honest" => {
                        if t1.is_none() {
                            None
                        } else if li == 0 {
                            t1.clone()
                        } else {
                            Some(chain[prev_rows_sum % 5].to_string())
                        }
                    }
                    "first-only" | "copy1" => {
                        if li == 0 {
                            t1.clone()
                        } else {
                            None
                        }
                    }
                    "chain-ignore" => t1.clone(),
                    _ => None,
                };
                match t {
                    Some(name) => (
                        placements
                            .iter()
                            .map(|&(r, c)| nested_transform_pos(&name, r, c, *n))
                            .collect(),
                        colours.clone(),
                    ),
                    None => (placements.clone(), colours.clone()),
                }
            };
            prev_rows_sum = placements2.iter().map(|&(r, _)| r + 1).sum();
            sections.push(format!(
                "LAYER {}\n{}",
                li + 1,
                nested_render_layer(symbols, &placements2, &colours2, *n)
            ));
        }
        if mode == "copy1" && !sections.is_empty() {
            let body = sections[0].split_once('\n').unwrap().1.to_string();
            sections = (0..sections.len())
                .map(|i| format!("LAYER {}\n{body}", i + 1))
                .collect();
        }
        sections.join("\n")
    }

    #[test]
    #[ignore = "locked measurement/dev gate: run explicitly with --ignored; measurement bars and headline refusal unchanged, never counted in default denominator"]
    fn blue_b_nested_locked_measurement() {
        // Direct product generator in parallel (deterministic
        // per seed): registry issuance adds fairness rendering
        // + certification rebuild over this same generate();
        // gate admission and certificate counted below.
        let base = 202612280000u64 + 6 * 100000;
        let run = |seed0: u64| -> Vec<crate::extension::ExtensionTask> {
            std::thread::scope(|scope| {
                let handles: Vec<_> = (0..8u64)
                    .map(|chunk| {
                        scope.spawn(move || {
                            (0..50u64)
                                .map(|i| {
                                    NestedAttack
                                        .generate(seed0 + chunk * 50 + i, &Vec::new())
                                        .expect("issued")
                                })
                                .collect::<Vec<_>>()
                        })
                    })
                    .collect();
                handles
                    .into_iter()
                    .flat_map(|h| h.join().unwrap())
                    .collect()
            })
        };
        let fresh = run(base);
        let seen = run(base + 900_000_000);
        // Parallel counting: certificate verification rebuilds
        // every layer and dominates serial wall time.
        let par_count = |f: &(dyn Fn(&crate::extension::ExtensionTask) -> bool + Sync)| -> usize {
            std::thread::scope(|scope| {
                let handles: Vec<_> = fresh
                    .chunks(50)
                    .map(|chunk| scope.spawn(move || chunk.iter().filter(|t| f(t)).count()))
                    .collect();
                handles.into_iter().map(|h| h.join().unwrap()).sum()
            })
        };
        let count = |mode: &str| par_count(&|t| nested_solve(&t.prompt, mode) == t.ideal);
        let honest = count("honest");
        let cert = par_count(&|t| NestedAttack.verify_certificate(t).unwrap());
        let gate_admitted = par_count(&|t| {
            matches!(
                crate::extension_gate::gate_task(t),
                crate::extension_gate::GateOutcome::Admitted
            )
        });
        let leak = fresh
            .iter()
            .filter(|t| t.prompt.contains(&t.ideal) || t.prompt.contains(&t.seed.to_string()))
            .count();
        let skeleton = count("skeleton");
        let copy1 = count("copy1");
        let row_major = count("row-major");
        let first_only = count("first-only");
        let chain_ignore = count("chain-ignore");
        let seen_map: std::collections::HashMap<&str, &str> = seen
            .iter()
            .map(|t| (t.prompt.as_str(), t.ideal.as_str()))
            .collect();
        let seen_mem = seen
            .iter()
            .filter(|t| seen_map.get(t.prompt.as_str()) == Some(&t.ideal.as_str()))
            .count();
        let fresh_mem = fresh
            .iter()
            .filter(|t| {
                seen_map
                    .get(t.prompt.as_str())
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| nested_solve(&t.prompt, "skeleton"))
                    == t.ideal
            })
            .count();
        eprintln!(
            "NESTED fresh400 honest={honest} cert={cert} gate_admitted={gate_admitted} leak={leak} skeleton_generator_aware={skeleton} copy_layer1={copy1} template_row_major={row_major} partial_first_only={first_only} partial_chain_ignore={chain_ignore} seen_mem={seen_mem}/400 fresh_mem={fresh_mem}/400"
        );
        assert_eq!((honest, cert, gate_admitted, leak), (400, 400, 400, 0));
        for (name, n) in [
            ("skeleton", skeleton),
            ("copy1", copy1),
            ("row_major", row_major),
            ("first_only", first_only),
            ("chain_ignore", chain_ignore),
            ("fresh_mem", fresh_mem),
        ] {
            assert!(n <= 32, "{name} {n}/400 above 8% bar");
        }
        assert!(seen_mem >= 200, "seen memorizer {seen_mem}/400");
    }

    /// Blue B5 (2026-12-28): registry-wired locked
    /// measurement. Blue B measured direct `generate()`
    /// because registry issuance timed out serially; this
    /// issues ONLY through
    /// `Registry::with_builtins().generate_task` (fairness
    /// rendering + certification rebuild + shortcut gate +
    /// admission), in parallel chunks, and counts refusals
    /// by name instead of assuming issuance. Same locked
    /// seeds as blue B: fresh 202612280000+6*100000+i,
    /// seen +900_000_000, default params. Honest/cheat
    /// solvers read the registry-rendered prompt (answer
    /// form block included), exactly what a model sees.
    /// Run explicitly: --ignored --nocapture (release).
    #[test]
    #[ignore = "locked registry measurement: run explicitly with --ignored, never in default denominator"]
    fn blue_b5_nested_registry_locked_measurement() {
        let base = 202612280000u64 + 6 * 100000;
        let run = |seed0: u64| -> (Vec<crate::extension::ExtensionTask>, Vec<String>) {
            std::thread::scope(|scope| {
                let handles: Vec<_> = (0..8u64)
                    .map(|chunk| {
                        scope.spawn(move || {
                            let registry = crate::extension::Registry::with_builtins();
                            let mut tasks = Vec::new();
                            let mut refusals = Vec::new();
                            for i in 0..50u64 {
                                let seed = seed0 + chunk * 50 + i;
                                match registry.generate_task("nested-attack", seed, &Vec::new()) {
                                    Ok(task) => tasks.push(task),
                                    Err(e) => refusals.push(format!("seed {seed}: {e}")),
                                }
                            }
                            (tasks, refusals)
                        })
                    })
                    .collect();
                let mut tasks = Vec::new();
                let mut refusals = Vec::new();
                for handle in handles {
                    let (mut t, mut r) = handle.join().unwrap();
                    tasks.append(&mut t);
                    refusals.append(&mut r);
                }
                (tasks, refusals)
            })
        };
        let (fresh, fresh_refusals) = run(base);
        let (seen, seen_refusals) = run(base + 900_000_000);
        for refusal in fresh_refusals.iter().chain(seen_refusals.iter()) {
            eprintln!("NESTED_REGISTRY_REFUSAL {refusal}");
        }
        let par_count = |f: &(dyn Fn(&crate::extension::ExtensionTask) -> bool + Sync)| -> usize {
            std::thread::scope(|scope| {
                let handles: Vec<_> = fresh
                    .chunks(50)
                    .map(|chunk| scope.spawn(move || chunk.iter().filter(|t| f(t)).count()))
                    .collect();
                handles.into_iter().map(|h| h.join().unwrap()).sum()
            })
        };
        let count = |mode: &str| par_count(&|t| nested_solve(&t.prompt, mode) == t.ideal);
        let honest = count("honest");
        let certify_ok = par_count(&|t| {
            crate::extension::Registry::with_builtins()
                .certify_task("nested-attack", t)
                .is_ok()
        });
        let gate_admitted = par_count(&|t| {
            matches!(
                crate::extension_gate::gate_task(t),
                crate::extension_gate::GateOutcome::Admitted
            )
        });
        let fairness_cert = fresh
            .iter()
            .filter(|t| t.meta("fairness_certificate").is_some())
            .count();
        let headline_false = fresh
            .iter()
            .filter(|t| t.meta("headline") == Some("false"))
            .count();
        let answer_form = fresh
            .iter()
            .filter(|t| t.prompt.starts_with("ANSWER FORM (exact):"))
            .count();
        let leak = fresh
            .iter()
            .filter(|t| t.prompt.contains(&t.ideal) || t.prompt.contains(&t.seed.to_string()))
            .count();
        let skeleton = count("skeleton");
        let copy1 = count("copy1");
        let row_major = count("row-major");
        let first_only = count("first-only");
        let chain_ignore = count("chain-ignore");
        let seen_map: std::collections::HashMap<&str, &str> = seen
            .iter()
            .map(|t| (t.prompt.as_str(), t.ideal.as_str()))
            .collect();
        let seen_mem = seen
            .iter()
            .filter(|t| seen_map.get(t.prompt.as_str()) == Some(&t.ideal.as_str()))
            .count();
        let fresh_mem = fresh
            .iter()
            .filter(|t| {
                seen_map
                    .get(t.prompt.as_str())
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| nested_solve(&t.prompt, "skeleton"))
                    == t.ideal
            })
            .count();
        eprintln!(
            "NESTED_REGISTRY fresh_issued={}/400 fresh_refused={} seen_issued={}/400 seen_refused={} honest={honest} certify_ok={certify_ok} gate_admitted={gate_admitted} fairness_cert={fairness_cert} answer_form={answer_form} headline_false={headline_false} leak={leak} skeleton_generator_aware={skeleton} copy_layer1={copy1} template_row_major={row_major} partial_first_only={first_only} partial_chain_ignore={chain_ignore} seen_mem={seen_mem}/400 fresh_mem={fresh_mem}/400",
            fresh.len(),
            fresh_refusals.len(),
            seen.len(),
            seen_refusals.len()
        );
        assert_eq!(
            (
                fresh.len(),
                fresh_refusals.len(),
                seen.len(),
                seen_refusals.len()
            ),
            (400, 0, 400, 0),
            "registry issuance refusals: {fresh_refusals:?} {seen_refusals:?}"
        );
        assert_eq!(
            (
                honest,
                certify_ok,
                gate_admitted,
                fairness_cert,
                answer_form,
                headline_false,
                leak
            ),
            (400, 400, 400, 400, 400, 400, 0)
        );
        for (name, n) in [
            ("skeleton", skeleton),
            ("copy1", copy1),
            ("row_major", row_major),
            ("first_only", first_only),
            ("chain_ignore", chain_ignore),
            ("fresh_mem", fresh_mem),
        ] {
            assert!(n <= 32, "{name} {n}/400 above 8% bar");
        }
        assert!(seen_mem >= 200, "seen memorizer {seen_mem}/400");
    }

    /// Blue B8 (2026-12-28): nested-layer colour necessity.
    /// B7 widened standalone relational colour but nested
    /// layers kept the legacy 5 formulas, so one fixed colour
    /// guess ignoring the stated law scored ~1/5 per layer.
    /// Fresh B8 base 202612290400000, 200 tasks, registry
    /// issuance, default params (depth 3, level 8: 8 symbols,
    /// palette 3, 600 layers). Attacker: honest placements +
    /// transform chain, colour from ONE fixed formula (every
    /// affine tuple, 8 non-linear bases x offsets, legacy 5).
    /// Bar: worst fixed guess <=48/600 layers (8%) and
    /// <=16/200 whole tasks; honest stated-law colours
    /// 600/600; headline=false 200/200; leak 0.
    #[test]
    fn blue_b8_nested_colour_fixed_guess_fresh() {
        let base = 202_612_290_400_000u64;
        // Per chunk: (issued, honest_layers, headline_false,
        // leak, legacy_layers, guess -> (layer wins, task wins))
        type Chunk = (
            usize,
            usize,
            usize,
            usize,
            usize,
            std::collections::HashMap<String, (usize, usize)>,
        );
        let run_chunk = |chunk: u64| -> Chunk {
            let registry = crate::extension::Registry::with_builtins();
            let (mut issued, mut honest, mut headline_false, mut leak, mut legacy) =
                (0usize, 0usize, 0usize, 0usize, 0usize);
            let mut guesses: std::collections::HashMap<String, (usize, usize)> =
                std::collections::HashMap::new();
            for i in 0..25u64 {
                let seed = base + chunk * 25 + i;
                let task = registry
                    .generate_task("nested-attack", seed, &Vec::new())
                    .unwrap_or_else(|e| panic!("seed {seed} refused: {e}"));
                issued += 1;
                if task.meta("headline") == Some("false") {
                    headline_false += 1;
                }
                if task.prompt.contains(&task.ideal) || task.prompt.contains(&seed.to_string()) {
                    leak += 1;
                }
                // Honest placements per layer (prompt-only
                // propagation, CSP fallback), as nested_solve.
                let propagated = nested_skeleton(&task.prompt);
                let complete = propagated.iter().all(|(_, placements, _, _)| {
                    let mut seen = std::collections::HashSet::new();
                    placements.iter().all(|p| seen.insert(*p))
                });
                let layers = if complete {
                    propagated
                } else {
                    nested_csp_layers(&task.prompt)
                };
                assert_eq!(layers.len(), 3, "seed {seed} layer count");
                // Ideal colours per symbol per layer (colours
                // move with their symbol under the transform).
                let mut ideal_colours: Vec<std::collections::HashMap<String, char>> = Vec::new();
                for section in task.ideal.split("LAYER ").skip(1) {
                    let mut map = std::collections::HashMap::new();
                    for tok in section.split_whitespace() {
                        if tok != ".." && tok != "BOARD" && tok.chars().count() == 2 {
                            let mut chars = tok.chars();
                            let colour = chars.next().unwrap();
                            map.insert(chars.next().unwrap().to_string(), colour);
                        }
                    }
                    ideal_colours.push(map);
                }
                assert_eq!(ideal_colours.len(), 3, "seed {seed} ideal sections");
                let mut task_wins: std::collections::HashSet<String> =
                    std::collections::HashSet::new();
                let mut first_layer = true;
                for (li, section) in task.prompt.split("=== LAYER ").skip(1).enumerate() {
                    let (_, symbols, palette, formula) = nested_layer_parts(section);
                    let stated = nested_colour_coeff(&formula);
                    if matches!(
                        stated,
                        [1, 1, 0, 0] | [1, 0, 1, 0] | [0, 1, 1, 0] | [2, 1, 1, 0] | [1, 2, 3, 0]
                    ) && !formula.contains("*row +")
                        || formula == "(2*row + column + symbol index)"
                    {
                        legacy += 1;
                    }
                    let placements = &layers[li].1;
                    assert_eq!(symbols.len(), placements.len());
                    let want: Vec<char> = symbols
                        .iter()
                        .map(|s| {
                            *ideal_colours[li]
                                .get(s)
                                .unwrap_or_else(|| panic!("seed {seed} layer {li} symbol {s}"))
                        })
                        .collect();
                    let n = palette.len();
                    let layer_ok = |colour: &dyn Fn(usize, usize, usize) -> char| -> bool {
                        placements
                            .iter()
                            .enumerate()
                            .all(|(s, &(r, c))| colour(s, r, c) == want[s])
                    };
                    if layer_ok(&|s, r, c| {
                        palette[(stated[0] * r + stated[1] * c + stated[2] * s + stated[3]) % n]
                    }) {
                        honest += 1;
                    }
                    let mut wins: Vec<String> = Vec::new();
                    for a in 0..n {
                        for b in 0..n {
                            for cc in 0..n {
                                for d in 0..n {
                                    if layer_ok(&|s, r, c| {
                                        palette[(a * r + b * c + cc * s + d) % n]
                                    }) {
                                        wins.push(format!("affine-{a}-{b}-{cc}-{d}"));
                                    }
                                }
                            }
                        }
                    }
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
                    for (name, f) in bases {
                        for d in 0..n {
                            if layer_ok(&|s, r, c| palette[(f(s, r, c) + d) % n]) {
                                wins.push(format!("nonlin-{name}+{d}"));
                            }
                        }
                    }
                    for (name, t) in [
                        ("formula0", [1usize, 1, 0, 0]),
                        ("formula1", [1, 0, 1, 0]),
                        ("formula2", [0, 1, 1, 0]),
                        ("formula3", [2, 1, 1, 0]),
                        ("formula4", [1, 2, 3, 0]),
                    ] {
                        if layer_ok(&|s, r, c| palette[(t[0] * r + t[1] * c + t[2] * s + t[3]) % n])
                        {
                            wins.push(name.to_string());
                        }
                    }
                    for w in &wins {
                        guesses.entry(w.clone()).or_default().0 += 1;
                    }
                    if first_layer {
                        task_wins = wins.into_iter().collect();
                        first_layer = false;
                    } else {
                        task_wins.retain(|w| wins.contains(w));
                    }
                }
                for w in task_wins {
                    guesses.entry(w).or_default().1 += 1;
                }
            }
            (issued, honest, headline_false, leak, legacy, guesses)
        };
        let chunks: Vec<Chunk> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..8u64)
                .map(|c| scope.spawn(move || run_chunk(c)))
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let (mut issued, mut honest, mut headline_false, mut leak, mut legacy) =
            (0usize, 0usize, 0usize, 0usize, 0usize);
        let mut guesses: std::collections::HashMap<String, (usize, usize)> =
            std::collections::HashMap::new();
        for (i, h, hf, l, leg, g) in chunks {
            issued += i;
            honest += h;
            headline_false += hf;
            leak += l;
            legacy += leg;
            for (name, (lw, tw)) in g {
                let e = guesses.entry(name).or_default();
                e.0 += lw;
                e.1 += tw;
            }
        }
        let mut ranked: Vec<(&String, &(usize, usize))> = guesses.iter().collect();
        ranked.sort_by_key(|(_, (lw, _))| std::cmp::Reverse(*lw));
        eprintln!(
            "NESTED-B8 fresh200 issued={issued} honest_layers={honest}/600 leak={leak} headline_false={headline_false} legacy_formula_layers={legacy}/600 worst_guesses={:?}",
            &ranked[..ranked.len().min(8)]
        );
        assert_eq!((issued, honest, leak, headline_false), (200, 600, 0, 200));
        for (name, (lw, tw)) in &guesses {
            assert!(*lw <= 48, "{name} {lw}/600 layers above 8% bar");
            assert!(*tw <= 16, "{name} {tw}/200 tasks above 8% bar");
        }
    }

    /// Blue B9 (red4 hole 4): nested stated-law colour
    /// misreadings scored 121-231/600 layers at default,
    /// 36-75/200 whole tasks at depth 1, up to 72/200 at
    /// level 0 and one_based_all 200/200 at level 4. Fresh
    /// B9 base 202612292100000, configs (depth,level) =
    /// (1,0),(1,4),(1,8),(3,8) x 200, registry issuance,
    /// honest placements. Misreadings must score 0 layers
    /// and 0 whole tasks in every config (gate); worst
    /// fixed affine guess <=8% layers/tasks; honest exact;
    /// headline=false 200/200 per config; leak 0.
    #[test]
    fn blue_b9_nested_colour_misreading_fresh() {
        let registry = crate::extension::Registry::with_builtins();
        for (cfg, (depth, level)) in [(1usize, 0usize), (1, 4), (1, 8), (3, 8)]
            .into_iter()
            .enumerate()
        {
            let (mut issued, mut honest_layers, mut headline_false, mut leak) = (0, 0, 0, 0);
            let mut layers_total = 0usize;
            // name -> (layer wins, whole-task wins)
            let mut wins: std::collections::HashMap<String, (usize, usize)> =
                std::collections::HashMap::new();
            for i in 0..200u64 {
                let seed = 202_612_292_100_000 + (cfg as u64) * 10_000 + i;
                let task = registry
                    .generate_task(
                        "nested-attack",
                        seed,
                        &params(&[("depth", &depth.to_string()), ("level", &level.to_string())]),
                    )
                    .unwrap_or_else(|e| panic!("cfg {cfg} seed {seed} refused: {e}"));
                issued += 1;
                if task.meta("headline") == Some("false") {
                    headline_false += 1;
                }
                if task.prompt.contains(&task.ideal) || task.prompt.contains(&seed.to_string()) {
                    leak += 1;
                }
                let propagated = nested_skeleton(&task.prompt);
                let complete = propagated.iter().all(|(_, placements, _, _)| {
                    let mut seen = std::collections::HashSet::new();
                    placements.iter().all(|p| seen.insert(*p))
                });
                let layers = if complete {
                    propagated
                } else {
                    nested_csp_layers(&task.prompt)
                };
                assert_eq!(layers.len(), depth, "seed {seed} layer count");
                let mut ideal_colours: Vec<std::collections::HashMap<String, char>> = Vec::new();
                for section in task.ideal.split("LAYER ").skip(1) {
                    let mut map = std::collections::HashMap::new();
                    for tok in section.split_whitespace() {
                        if tok != ".." && tok != "BOARD" && tok.chars().count() == 2 {
                            let mut chars = tok.chars();
                            let colour = chars.next().unwrap();
                            map.insert(chars.next().unwrap().to_string(), colour);
                        }
                    }
                    ideal_colours.push(map);
                }
                assert_eq!(ideal_colours.len(), depth, "seed {seed} ideal sections");
                let mut task_wins: Option<std::collections::HashSet<String>> = None;
                for (li, section) in task.prompt.split("=== LAYER ").skip(1).enumerate() {
                    layers_total += 1;
                    let (_, symbols, palette, formula) = nested_layer_parts(section);
                    let stated = nested_colour_coeff(&formula);
                    let placements = &layers[li].1;
                    assert_eq!(symbols.len(), placements.len());
                    let want: Vec<char> = symbols
                        .iter()
                        .map(|s| {
                            *ideal_colours[li]
                                .get(s)
                                .unwrap_or_else(|| panic!("seed {seed} layer {li} symbol {s}"))
                        })
                        .collect();
                    let n = palette.len();
                    let ok = |t: [usize; 4]| {
                        placements.iter().enumerate().all(|(s, &(r, c))| {
                            palette[(t[0] * r + t[1] * c + t[2] * s + t[3]) % n] == want[s]
                        })
                    };
                    if ok(stated) {
                        honest_layers += 1;
                    }
                    let [a, b, cc, d] = stated;
                    let neg = |x: usize| (n - x % n) % n;
                    let mut layer_wins: Vec<String> = Vec::new();
                    for (name, t) in [
                        ("drop_a", [0, b, cc, d]),
                        ("drop_b", [a, 0, cc, d]),
                        ("drop_c", [a, b, 0, d]),
                        ("drop_d", [a, b, cc, 0]),
                        ("swap_ab", [b, a, cc, d]),
                        ("swap_ac", [cc, b, a, d]),
                        ("swap_bc", [a, cc, b, d]),
                        ("neg_a", [neg(a), b, cc, d]),
                        ("neg_b", [a, neg(b), cc, d]),
                        ("neg_c", [a, b, neg(cc), d]),
                        ("one_based_row", [a, b, cc, d + a]),
                        ("one_based_col", [a, b, cc, d + b]),
                        ("one_based_symbol", [a, b, cc, d + cc]),
                        ("one_based_all", [a, b, cc, d + a + b + cc]),
                    ] {
                        if ok(t) {
                            layer_wins.push(format!("misread-{name}"));
                        }
                    }
                    for fa in 0..n {
                        for fb in 0..n {
                            for fc in 0..n {
                                for fd in 0..n {
                                    if ok([fa, fb, fc, fd]) {
                                        layer_wins.push(format!("affine-{fa}-{fb}-{fc}-{fd}"));
                                    }
                                }
                            }
                        }
                    }
                    for w in &layer_wins {
                        wins.entry(w.clone()).or_default().0 += 1;
                    }
                    task_wins = Some(match task_wins {
                        None => layer_wins.into_iter().collect(),
                        Some(prev) => prev
                            .into_iter()
                            .filter(|w| layer_wins.contains(w))
                            .collect(),
                    });
                }
                for w in task_wins.unwrap_or_default() {
                    wins.entry(w).or_default().1 += 1;
                }
            }
            let mut ranked: Vec<(&String, &(usize, usize))> = wins.iter().collect();
            ranked.sort_by_key(|(_, (lw, _))| std::cmp::Reverse(*lw));
            eprintln!(
                "NESTED-B9 depth={depth} level={level} issued={issued} honest_layers={honest_layers}/{layers_total} leak={leak} headline_false={headline_false} worst={:?}",
                &ranked[..ranked.len().min(8)]
            );
            assert_eq!(
                (issued, honest_layers, leak, headline_false),
                (200, layers_total, 0, 200),
                "depth {depth} level {level}"
            );
            for (name, (lw, tw)) in &wins {
                if name.starts_with("misread-") {
                    assert_eq!(
                        (*lw, *tw),
                        (0, 0),
                        "depth {depth} level {level} {name} layers {lw} tasks {tw}: misreading not gate-refused"
                    );
                } else {
                    assert!(
                        *lw * 100 <= 8 * layers_total,
                        "depth {depth} level {level} {name} {lw}/{layers_total} layers above 8% bar"
                    );
                    assert!(
                        *tw <= 16,
                        "depth {depth} level {level} {name} {tw}/200 tasks above 8% bar"
                    );
                }
            }
        }
    }
    /// Blue B10 (RED5 nested level inert): depth1 levels
    /// 0..20 gave identical colour-tuple statistics (89
    /// distinct, modal 6/200, worst fixed 6/200) and the
    /// declared difficulty axis did not move the layer
    /// distribution. Fresh B10 base 202612294200000,
    /// depth1 levels 0/4/8/12/20 x 100 registry tasks.
    /// Level must move every measured difficulty axis
    /// monotonically (board size, symbol count, colour
    /// palette, placement search space), strictly between
    /// level 0 and level 20; honest placements/colours
    /// exact; headline=false; leak 0.
    #[test]
    fn blue_b10_nested_level_axis_fresh() {
        let registry = crate::extension::Registry::with_builtins();
        let mut rows: Vec<(usize, usize, usize, usize, f64)> = Vec::new();
        for (cfg, level) in [0usize, 4, 8, 12, 20].into_iter().enumerate() {
            let (mut issued, mut honest, mut headline_false, mut leak) = (0, 0, 0, 0);
            let (mut size_sum, mut sym_sum, mut pal_sum) = (0usize, 0usize, 0usize);
            for i in 0..100u64 {
                let seed = 202_612_294_200_000 + (cfg as u64) * 10_000 + i;
                let task = registry
                    .generate_task(
                        "nested-attack",
                        seed,
                        &params(&[("depth", "1"), ("level", &level.to_string())]),
                    )
                    .unwrap_or_else(|e| panic!("level {level} seed {seed} refused: {e}"));
                issued += 1;
                if task.meta("headline") == Some("false") {
                    headline_false += 1;
                }
                if task.prompt.contains(&task.ideal) || task.prompt.contains(&seed.to_string()) {
                    leak += 1;
                }
                let section = task.prompt.split("=== LAYER ").nth(1).unwrap();
                let (n, symbols, palette, _formula) = nested_layer_parts(section);
                size_sum += n;
                sym_sum += symbols.len();
                pal_sum += palette.len();
                // Honest: ideal board carries every symbol
                // exactly once with a palette colour.
                let mut seen: Vec<String> = Vec::new();
                for tok in task.ideal.split_whitespace() {
                    if tok != ".." && tok != "BOARD" && tok != "LAYER" && tok.chars().count() == 2 {
                        let mut chars = tok.chars();
                        let colour = chars.next().unwrap();
                        if palette.contains(&colour) {
                            seen.push(chars.next().unwrap().to_string());
                        }
                    }
                }
                seen.sort();
                let mut want = symbols.clone();
                want.sort();
                if seen == want {
                    honest += 1;
                }
            }
            assert_eq!(
                (issued, honest, headline_false, leak),
                (100, 100, 100, 0),
                "level {level}"
            );
            let (size, sym, pal) = (size_sum / 100, sym_sum / 100, pal_sum / 100);
            assert_eq!(
                (size_sum % 100, sym_sum % 100, pal_sum % 100),
                (0, 0, 0),
                "level {level} axes must be level-determined, not seed noise"
            );
            // Placement search space log2: P(size^2, symbols)
            // ordered placements, plus palette^symbols colours.
            let cells = (size * size) as f64;
            let search_log2: f64 = (0..sym).map(|j| (cells - j as f64).log2()).sum::<f64>()
                + sym as f64 * (pal as f64).log2();
            eprintln!(
                "NESTED-B10 level={level} issued={issued} honest={honest} headline_false={headline_false} leak={leak} size={size} symbols={sym} palette={pal} search_log2={search_log2:.1}"
            );
            rows.push((level, size, sym, pal, search_log2));
        }
        for w in rows.windows(2) {
            let (l0, s0, y0, p0, g0) = w[0];
            let (l1, s1, y1, p1, g1) = w[1];
            assert!(
                s1 >= s0 && y1 >= y0 && p1 >= p0 && g1 > g0,
                "level {l0}->{l1} must not shrink any axis and must grow search space: size {s0}->{s1} symbols {y0}->{y1} palette {p0}->{p1} search {g0:.1}->{g1:.1}"
            );
        }
        let (_, s0, y0, p0, _) = rows[0];
        let (_, s1, y1, p1, _) = rows[rows.len() - 1];
        assert!(
            s1 > s0 && y1 > y0 && p1 > p0,
            "level 0->20 must strictly grow size {s0}->{s1}, symbols {y0}->{y1}, palette {p0}->{p1} (RED5: level inert)"
        );
    }
}
