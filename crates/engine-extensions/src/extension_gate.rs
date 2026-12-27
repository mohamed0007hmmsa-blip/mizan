//! Mandatory anti-shortcut admission gate for the five grid
//! extension branches (glyph-drawing, relational-rules,
//! nested-attack, mosaic, chained-nested-v5), integrated
//! 2026-12-21 from the
//! heartbeat prototype (Team C, 20:04 rung: 40/40 issued, 0
//! cheap-solved, 0 held-out violations per branch at default
//! params), and for the four redesigned language branches
//! (noise-channel-v2, mixed-language-v2,
//! crosslingual-invariance-v2, noise-distort-letter-v2,
//! integrated 2026-12-21 22:16 rung from the accepted isolated
//! redesigns), and for the four language v4 branches
//! (noise-channel-v4, mixed-language-v4,
//! crosslingual-invariance-v4, noise-distort-letter-v4,
//! integrated 2026-12-25 next33 from red/blue cycle 2: fresh
//! 24-entry lexicon, 24 parameterized operators, 3 composed
//! ops; the baselines are the red2 partial-ignore ablations
//! permanently — op-blind / one-op / two-op-guess-last /
//! translation-or-value-blind / length-only / op-position /
//! both-blind / constant / copy / digit-or-donor-trivial —
//! and a task any ablation reproduces is refused issuance,
//! refusal rate reported. The component-blind template
//! ceiling (100%) is NOT a gate baseline; it is the declared
//! residual that narrows the claim to binding+composition
//! and keeps headline=false). The OLD language branches (noise-channel,
//! mixed-language, noise-distort-letter,
//! crosslingual-invariance) are NOT gated here: their default
//! form space is mechanically shortcut-solvable, so they stay
//! explicitly labelled not-gated. Claiming a gate for them
//! would be false.
//!
//! Every baseline is a prompt-only function: it reads exactly
//! what the tested model reads and produces a candidate answer
//! without implementing the branch's stated construction laws
//! (surface fills, cycles, skeletons, copies). The ideal is
//! used solely to test equality, which is the gate decision.
//! All four gated branches are exact-ideal, so equality is the
//! verdict-1 test. A candidate reproduced by any named baseline
//! is refused admission; there is no opt-out. Prompt-parse
//! failure on a gated branch is fail-closed rejection: a task
//! the gate cannot read is a task the gate cannot clear.
//!
//! Honest bound: the gate bounds only the named baselines per
//! branch (glyph 9, relational 9, nested 6, mosaic 5,
//! chained-nested-v5 22, noise-channel-v2 10,
//! mixed-language-v2 14, crosslingual-invariance-v2 10,
//! noise-distort-letter-v2 9, each language-v4 branch 10). Some language baselines are
//! structurally unable to reproduce the ideal (e.g.
//! ignore-glyph output never contains the glyph); they are
//! named anyway so the bound is explicit, and the meaningful
//! load evidence is the partial/mechanical/memorizer classes. Since v5 (nonlinear coupling
//! q*((x*y) mod n) + deranged row permutation), row-pattern /
//! template / arithmetic-progression attackers ARE baselines:
//! they no longer solve by construction, and any issued task
//! one of them reproduces is refused. It does
//! not bound stronger search, difficulty, or validity, and a
//! gated label must never be read as such a claim. One
//! consequence is intended: glyph `mode=symbols` (and
//! `margin=0`) prints the exact bitmap that is the ideal, so
//! bitmap-only reproduces every such task and the gate refuses
//! them all — that form is a copy task, not a measurement.

use crate::extension::ExtensionTask;

/// Branches with a defined prompt-visible cheap-baseline class.
/// Exactly these thirteen are shortcut-gated; every other
/// extension branch is labelled not-gated.
pub const GATED_BRANCHES: [&str; 13] = [
    "glyph-drawing",
    "relational-rules",
    "nested-attack",
    "mosaic",
    "chained-nested-v5",
    "noise-channel-v2",
    "mixed-language-v2",
    "crosslingual-invariance-v2",
    "noise-distort-letter-v2",
    "noise-channel-v4",
    "mixed-language-v4",
    "crosslingual-invariance-v4",
    "noise-distort-letter-v4",
];

/// Named cheap baselines per gated branch (the gate's bound).
pub fn baseline_names(branch: &str) -> Option<&'static [&'static str]> {
    match branch {
        "glyph-drawing" => Some(&[
            "all-dot",
            "all-hash",
            "bitmap-only-dot-pad",
            "distractor-cycle-fill",
            "repeat-bitmap-first-row",
            "checkerboard-hash-dot",
            // Cheap composed baselines (next33 red/blue): red1
            // won by composing two tricks, so compositions of
            // the single-trick baselines are gated too.
            "composed-bitmap-over-cycle",
            "composed-bitmap-over-checkerboard",
            "composed-first-row-over-cycle",
        ]),
        "relational-rules" => Some(&[
            "empty-board",
            "row-major-symbols",
            "diagonal-symbols",
            "anchor-only",
            "reverse-row-major",
            "fill-first-token",
            "composed-anchor-over-row-major",
            "composed-anchor-over-diagonal",
            "composed-diagonal-over-row-major",
        ]),
        "nested-attack" => Some(&[
            "skeleton-empty-boards",
            "skeleton-row-major",
            "copy-layer1-to-all",
            "plan-only-no-boards",
            "composed-copy-layer1-over-row-major",
            "composed-row-major-over-copy-layer1",
        ]),
        "chained-nested-v5" => Some(&[
            "no-binding-base-params",
            "memorized-v3-formula",
            "bind-first-only",
            "ignore-position",
            "ignore-offset",
            "ignore-step",
            "copy-layer0-to-all",
            "constant-first-symbol",
            "bind-last-only",
            "stale-probe",
            "lag-probe",
            "v1-only",
            "v2-only",
            "rowpattern-q0",
            "rowpattern-q0-perm-aware",
            "perm-ignoring",
            "template-separable",
            "row-arith",
            "col-arith",
            "row-arith-wrapaware",
            "col-arith-wrapaware",
            "row-poly2-wrapaware",
        ]),
        "mosaic" => Some(&[
            "fill-palette0-phrase0",
            "checkerboard-palette",
            "row-cycle-palette",
            "phrase-repeat-glyphs",
            "column-cycle-palette",
        ]),
        "noise-channel-v2" => Some(&[
            "decode-copy",
            "surface-rule",
            "priming-follow",
            "rotate-only",
            "shift-only",
            "constant",
            "ignore-ending",
            "ignore-rotate",
            "nearest-example",
            "wrong-code",
        ]),
        "mixed-language-v2" => Some(&[
            "extraction-copy",
            "old-dictionary",
            "position-pattern-usual-meanings",
            "copy-template-first-token",
            "priming-follow",
            "single-language",
            "template-memorizer-fixed-values",
            "literal-sentence",
            "ignore-legend",
            "precedence",
            "no-separator-restart",
            "wrong-target-language",
            "reverse-operators",
            "value-off-by-one",
        ]),
        "crosslingual-invariance-v2" => Some(&[
            "arithmetic-only-ignore-ending",
            "translation-only",
            "canonical-dictionary-memorizer",
            "literal-copy",
            "priming-follow",
            "single-language-only",
            "only-ending",
            "ignore-rotate",
            "ignore-shift",
            "wrong-target-language",
        ]),
        "noise-distort-letter-v2" => Some(&[
            "reverse-copy",
            "literal-copy",
            "memorizer-fixed-params",
            "dictionary-nearest",
            "ignore-glyph",
            "ignore-shift",
            "ignore-symbol",
            "copy-nearest-example",
            "reverse-example",
        ]),
        "noise-channel-v4" | "crosslingual-invariance-v4" => Some(
            crate::lang_v4::v4_baseline_names(if branch == "noise-channel-v4" {
                crate::lang_v4::V4Branch::Noise
            } else {
                crate::lang_v4::V4Branch::Cross
            }),
        ),
        "mixed-language-v4" => Some(crate::lang_v4::v4_baseline_names(
            crate::lang_v4::V4Branch::Mixed,
        )),
        "noise-distort-letter-v4" => Some(crate::lang_v4::v4_baseline_names(
            crate::lang_v4::V4Branch::Distort,
        )),
        _ => None,
    }
}

/// True iff `branch` is shortcut-gated in product issuance.
pub fn is_gated(branch: &str) -> bool {
    baseline_names(branch).is_some()
}

/// Per-entry `shortcut_gate` label: gated branches name their
/// baseline count; every other branch is explicitly not-gated.
pub fn shortcut_gate_label(branch: &str) -> String {
    match baseline_names(branch) {
        Some(names) => format!(
            "full:{}-prompt-visible-cheap-baselines:{branch}",
            names.len()
        ),
        None => "not-gated:no-cheap-baseline-class-defined-for-this-branch;\
                 redesign-pending-do-not-read-as-shortcut-gated"
            .to_string(),
    }
}

/// Outcome of gating one task.
#[derive(Clone, Debug, PartialEq)]
pub enum GateOutcome {
    /// Branch has no baseline class; not gated (labelled so).
    NotGated,
    /// No named baseline reproduces the ideal.
    Admitted,
    /// Named baselines reproduce the ideal exactly.
    CheapSolved(Vec<&'static str>),
    /// Gated branch whose prompt the gate cannot parse:
    /// fail-closed rejection, never a silent pass.
    Unparseable(String),
}

/// Gate one task. Baselines see the prompt only; the ideal is
/// compared afterwards, solely for the admission decision.
pub fn gate_task(task: &ExtensionTask) -> GateOutcome {
    let Some(names) = baseline_names(&task.extension) else {
        return GateOutcome::NotGated;
    };
    // Baselines parse the public rules; the spec-rendered
    // answer-form block is not part of any family's grammar.
    let rules = crate::fairness::strip_answer_form(&task.extension, &task.prompt);
    match baseline_answers(&task.extension, rules) {
        Ok(answers) => {
            debug_assert_eq!(answers.len(), names.len());
            let solvers: Vec<&'static str> = names
                .iter()
                .zip(answers.iter())
                .filter(|(_, answer)| *answer == &task.ideal)
                .map(|(name, _)| *name)
                .collect();
            if solvers.is_empty() {
                GateOutcome::Admitted
            } else {
                GateOutcome::CheapSolved(solvers)
            }
        }
        Err(e) => GateOutcome::Unparseable(e),
    }
}

/// Prompt-only baseline answers, in `baseline_names` order.
fn baseline_answers(branch: &str, prompt: &str) -> Result<Vec<String>, String> {
    match branch {
        "glyph-drawing" => glyph_baselines(prompt),
        "relational-rules" => Ok(relational_baselines(&parse_relational(prompt)?)),
        "nested-attack" => nested_baselines(prompt),
        "chained-nested-v5" => chained_baselines(prompt),
        "mosaic" => mosaic_baselines(prompt),
        "noise-channel-v2" => crate::lang_v2::noise_v2_baselines(prompt),
        "mixed-language-v2" => crate::lang_v2::mixed_v2_baselines(prompt),
        "crosslingual-invariance-v2" => crate::lang_v2::cross_v2_baselines(prompt),
        "noise-distort-letter-v2" => crate::lang_v2::distort_v2_baselines(prompt),
        "noise-channel-v4" => crate::lang_v4::v4_baselines(crate::lang_v4::V4Branch::Noise, prompt),
        "mixed-language-v4" => {
            crate::lang_v4::v4_baselines(crate::lang_v4::V4Branch::Mixed, prompt)
        }
        "crosslingual-invariance-v4" => {
            crate::lang_v4::v4_baselines(crate::lang_v4::V4Branch::Cross, prompt)
        }
        "noise-distort-letter-v4" => {
            crate::lang_v4::v4_baselines(crate::lang_v4::V4Branch::Distort, prompt)
        }
        _ => Err(format!("no baseline class for branch {branch:?}")),
    }
}

// ---------- parsing helpers (prompt text only) ----------

fn parse_usize_after(prompt: &str, marker: &str) -> Result<usize, String> {
    let rest = prompt
        .split(marker)
        .nth(1)
        .ok_or_else(|| format!("prompt lacks marker {marker:?}"))?;
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits
        .parse::<usize>()
        .map_err(|_| format!("no number after marker {marker:?}"))
}

fn bounded(n: usize, what: &str) -> Result<usize, String> {
    if n == 0 || n > 512 {
        Err(format!("{what} size {n} outside gate bound 1..=512"))
    } else {
        Ok(n)
    }
}

// ---------- glyph-drawing ----------

fn glyph_baselines(prompt: &str) -> Result<Vec<String>, String> {
    // Canonical bitmap block, present in both prompt forms.
    let after = prompt
        .split("is:\n")
        .nth(1)
        .ok_or("glyph prompt lacks bitmap block")?;
    let bitmap: Vec<Vec<char>> = after
        .lines()
        .take_while(|line| !line.is_empty() && line.chars().all(|c| matches!(c, '#' | 'o' | '.')))
        .map(|line| line.chars().collect())
        .collect();
    if bitmap.is_empty() || bitmap.iter().any(|row| row.len() != bitmap[0].len()) {
        return Err("glyph bitmap block is empty or ragged".to_string());
    }
    // Stated ink/dot/empty symbols (defaults '#', 'o', '.').
    let symbol_after = |marker: &str, default: char| -> char {
        prompt
            .split(marker)
            .nth(1)
            .and_then(|rest| rest.chars().next())
            .unwrap_or(default)
    };
    let (ink, dot, empty) = if prompt.contains("using symbols only") {
        // "... characters: '#' for the letter body, 'o' for its
        // dots (if any), '.' for empty cells."
        (
            symbol_after("characters: '", '#'),
            symbol_after("letter body, '", 'o'),
            symbol_after("(if any), '", '.'),
        )
    } else {
        (
            symbol_after("use '", '#'),
            symbol_after("for the letter body, '", 'o'),
            symbol_after("(if any), '", '.'),
        )
    };
    let map_cell = |c: char| match c {
        '#' => ink,
        'o' => dot,
        _ => empty,
    };
    let mapped: Vec<Vec<char>> = bitmap
        .iter()
        .map(|row| row.iter().map(|&c| map_cell(c)).collect())
        .collect();

    let (width, height, bx, by, seq): (usize, usize, usize, usize, Vec<char>) =
        if prompt.contains("using symbols only") {
            // Symbols-only form: the printed bitmap IS the ideal
            // (up to the stated symbol substitution), so
            // bitmap-only reproduces it and the gate refuses.
            (mapped[0].len(), mapped.len(), 0, 0, Vec::new())
        } else {
            let width = bounded(parse_usize_after(prompt, "grid of ")?, "glyph width")?;
            let height = bounded(parse_usize_after(prompt, " columns and ")?, "glyph height")?;
            let bx = parse_usize_after(prompt, "starting at column ")?;
            let by = parse_usize_after(prompt, ", row ")?;
            let seq_text = prompt
                .split("repeating: \"")
                .nth(1)
                .and_then(|rest| rest.split('"').next())
                .ok_or("glyph prompt lacks distractor sequence")?;
            let seq: Vec<char> = seq_text.chars().collect();
            if seq.is_empty() {
                return Err("glyph distractor sequence is empty".to_string());
            }
            (width, height, bx, by, seq)
        };

    let render = |cell: &dyn Fn(usize, usize) -> char| -> String {
        (0..height)
            .map(|r| (0..width).map(|c| cell(r, c)).collect::<String>())
            .collect::<Vec<_>>()
            .join("\n")
    };
    let bitmap_at = |r: usize, c: usize| -> Option<char> {
        if r >= by && c >= bx {
            mapped.get(r - by).and_then(|row| row.get(c - bx)).copied()
        } else {
            None
        }
    };
    let base = vec![
        render(&|_, _| empty),
        render(&|_, _| ink),
        render(&|r, c| bitmap_at(r, c).unwrap_or(empty)),
        if seq.is_empty() {
            render(&|_, _| empty)
        } else {
            render(&|r, c| seq[(r * width + c) % seq.len()])
        },
        render(&|_, c| mapped[0].get(c).copied().unwrap_or(empty)),
        render(&|r, c| if (r + c) % 2 == 0 { ink } else { empty }),
    ];
    let empty_s = empty.to_string();
    let mut answers = base.clone();
    answers.push(crate::drawing_anticheat::composed_overlay(
        &base[2], &base[3], &empty_s,
    ));
    answers.push(crate::drawing_anticheat::composed_overlay(
        &base[2], &base[5], &empty_s,
    ));
    answers.push(crate::drawing_anticheat::composed_overlay(
        &base[4], &base[3], &empty_s,
    ));
    Ok(answers)
}

// ---------- relational-rules (also nested layers) ----------

struct RelationalParts {
    n: usize,
    symbols: Vec<String>,
    palette: Vec<String>,
    anchor: Option<(String, usize, usize)>, // symbol, row0, col0
}

fn parse_relational(prompt: &str) -> Result<RelationalParts, String> {
    let n = bounded(parse_usize_after(prompt, "Board ")?, "board")?;
    let symbols_segment = prompt
        .split("one per symbol: ")
        .nth(1)
        .and_then(|rest| rest.split(". Every other cell").next())
        .ok_or("relational prompt lacks symbol list")?;
    let symbols: Vec<String> = symbols_segment
        .split_whitespace()
        .map(|s| s.to_string())
        .collect();
    if symbols.is_empty() {
        return Err("relational symbol list is empty".to_string());
    }
    let palette_segment = prompt
        .split("palette = [")
        .nth(1)
        .and_then(|rest| rest.split(']').next())
        .ok_or("relational prompt lacks palette")?;
    let palette: Vec<String> = palette_segment
        .split_whitespace()
        .map(|s| s.to_string())
        .collect();
    if palette.is_empty() {
        return Err("relational palette is empty".to_string());
    }
    // Anchor rule: "<symbol> is at row R, column C" (1-based).
    let mut anchor = None;
    for (pos, _) in prompt.match_indices(" is at row ") {
        let symbol = prompt[..pos]
            .split_whitespace()
            .next_back()
            .unwrap_or("")
            .to_string();
        let rest = &prompt[pos + " is at row ".len()..];
        let row: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
        if let Some(col_rest) = rest.split(", column ").nth(1) {
            let col: String = col_rest
                .chars()
                .take_while(|c| c.is_ascii_digit())
                .collect();
            if let (Ok(row), Ok(col)) = (row.parse::<usize>(), col.parse::<usize>()) {
                if row >= 1 && col >= 1 && symbols.contains(&symbol) {
                    anchor = Some((symbol, row - 1, col - 1));
                    break;
                }
            }
        }
    }
    Ok(RelationalParts {
        n,
        symbols,
        palette,
        anchor,
    })
}

fn render_board(n: usize, placements: &[(usize, usize, String)]) -> String {
    let mut grid = vec![vec!["..".to_string(); n]; n];
    for (r, c, token) in placements {
        if *r < n && *c < n {
            grid[*r][*c] = token.clone();
        }
    }
    grid.iter()
        .map(|row| row.join(" "))
        .collect::<Vec<_>>()
        .join("\n")
}

fn relational_baselines(parts: &RelationalParts) -> Vec<String> {
    let (n, symbols, palette) = (parts.n, &parts.symbols, &parts.palette);
    let token = |symbol: &str| format!("{}{}", palette[0], symbol);
    let row_major: Vec<(usize, usize, String)> = symbols
        .iter()
        .enumerate()
        .map(|(i, s)| (i / n, i % n, token(s)))
        .collect();
    let base = vec![
        render_board(n, &[]),
        render_board(n, &row_major),
        render_board(
            n,
            &symbols
                .iter()
                .enumerate()
                .map(|(i, s)| (i, i, token(s)))
                .collect::<Vec<_>>(),
        ),
        match &parts.anchor {
            Some((symbol, r, c)) => render_board(n, &[(*r, *c, token(symbol))]),
            None => render_board(n, &[]),
        },
        render_board(
            n,
            &symbols
                .iter()
                .rev()
                .enumerate()
                .map(|(i, s)| (i / n, i % n, token(s)))
                .collect::<Vec<_>>(),
        ),
        render_board(
            n,
            &(0..n)
                .flat_map(|r| (0..n).map(move |c| (r, c, token(&symbols[0]))))
                .collect::<Vec<_>>(),
        ),
    ];
    let mut answers = base.clone();
    answers.push(crate::drawing_anticheat::composed_overlay(
        &base[3], &base[1], "..",
    ));
    answers.push(crate::drawing_anticheat::composed_overlay(
        &base[3], &base[2], "..",
    ));
    answers.push(crate::drawing_anticheat::composed_overlay(
        &base[2], &base[1], "..",
    ));
    answers
}

// ---------- nested-attack ----------

fn nested_render(layers: &[RelationalParts], mode: &str) -> String {
    let mut out: Vec<String> = Vec::new();
    for (li, layer) in layers.iter().enumerate() {
        out.push(format!("LAYER {}", li + 1));
        let positions: Vec<(usize, usize)> = match mode {
            "row-major" => (0..layer.symbols.len())
                .map(|i| (i / layer.n, i % layer.n))
                .collect(),
            _ => vec![(0, 0); layer.symbols.len()],
        };
        for (symbol, (r, c)) in layer.symbols.iter().zip(positions.iter()) {
            out.push(format!("{symbol} {} {}", r + 1, c + 1));
        }
        if mode != "plan-only" {
            out.push("BOARD".to_string());
            let placements: Vec<(usize, usize, String)> = layer
                .symbols
                .iter()
                .zip(positions.iter())
                .map(|(s, (r, c))| (*r, *c, format!("{}{}", layer.palette[0], s)))
                .collect();
            out.push(render_board(layer.n, &placements));
        }
    }
    out.join("\n")
}

fn nested_baselines(prompt: &str) -> Result<Vec<String>, String> {
    let mut layers = Vec::new();
    for section in prompt.split("=== LAYER ").skip(1) {
        layers.push(parse_relational(section)?);
    }
    if layers.is_empty() {
        return Err("nested prompt has no layer sections".to_string());
    }
    let first = nested_render(&layers[..1], "row-major");
    let body = first
        .split_once('\n')
        .map(|(_, rest)| rest.to_string())
        .unwrap_or_default();
    let copy_all = (0..layers.len())
        .map(|i| format!("LAYER {}\n{body}", i + 1))
        .collect::<Vec<_>>()
        .join("\n");
    let base = vec![
        nested_render(&layers, "empty"),
        nested_render(&layers, "row-major"),
        copy_all,
        nested_render(&layers, "plan-only"),
    ];
    let mut answers = base.clone();
    answers.push(crate::drawing_anticheat::composed_overlay(
        &base[2], &base[1], "..",
    ));
    answers.push(crate::drawing_anticheat::composed_overlay(
        &base[1], &base[2], "..",
    ));
    Ok(answers)
}

// ---------- chained-nested-v5 ----------

/// Prompt-only cheap baselines for chained layers. Every
/// baseline reads exactly the printed spec (grid size, stated
/// coefficients, base parameters, probe cells) and then fails
/// to sustain the binding in one named way, or (v5 additions)
/// sustains the binding but constructs each grid by a named
/// row-pattern/template/arithmetic shortcut instead of the
/// stated nonlinear coupling. The honest solver is not a
/// baseline.
fn chained_baselines(prompt: &str) -> Result<Vec<String>, String> {
    const ALPHABET: [char; 7] = ['.', '#', '+', 'o', 'x', '@', '%'];
    let all_lines: Vec<&str> = prompt.lines().collect();
    // Issued prompts carry the registry fairness answer-form
    // block before the branch prompt; parse the branch part.
    let start = all_lines
        .iter()
        .position(|line| *line == "CHAINED LAYERS V5")
        .ok_or("chained prompt lacks CHAINED LAYERS V5 header")?;
    let lines: Vec<&str> = all_lines[start..].to_vec();
    let n = bounded(parse_usize_after(prompt, "grid: ")?, "chained grid")?;
    if ![5usize, 9, 11].contains(&n) {
        return Err(format!(
            "chained grid size {n} outside gate bound {{5, 9, 11}}"
        ));
    }
    let depth = parse_usize_after(prompt, "depth: ")?;
    if !(3..=6).contains(&depth) {
        return Err(format!("chained depth {depth} outside gate bound 3..=6"));
    }
    // Coupling q and deranged row permutation pi (v5 rule line).
    let rule = lines
        .iter()
        .find(|line| line.starts_with("rule:"))
        .ok_or("chained prompt lacks rule line")?;
    let q_rest = rule
        .split("the symbol index is (o + t*x + y + ")
        .nth(1)
        .ok_or("chained rule lacks coupling marker")?;
    let q_digits: String = q_rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    let q: usize = q_digits.parse().map_err(|_| "bad chained coupling q")?;
    if !(1..=6).contains(&q) || !q_rest[q_digits.len()..].starts_with("*((x*y) mod n)) mod 7") {
        return Err("chained coupling q outside 1..=6 or malformed".to_string());
    }
    let pi_text = rule
        .split("where pi = [")
        .nth(1)
        .and_then(|rest| rest.split(']').next())
        .ok_or("chained rule lacks pi list")?;
    let pi: Vec<usize> = pi_text
        .split(", ")
        .map(|v| {
            v.parse::<usize>()
                .map_err(|_| "bad chained pi entry".to_string())
        })
        .collect::<Result<_, _>>()?;
    let mut sorted = pi.clone();
    sorted.sort_unstable();
    if pi.len() != n
        || sorted != (0..n).collect::<Vec<_>>()
        || pi.iter().enumerate().any(|(i, &v)| v == i)
    {
        return Err("chained pi is not a deranged permutation".to_string());
    }
    // Coefficients, by literal markers in the derivation line.
    let derivation = lines
        .iter()
        .find(|line| line.starts_with("derivation:"))
        .ok_or("chained prompt lacks derivation line")?;
    let mut cursor = *derivation;
    let mut take = |marker: &str| -> Result<usize, String> {
        let at = cursor
            .find(marker)
            .ok_or_else(|| format!("chained derivation lacks marker {marker:?}"))?;
        cursor = &cursor[at + marker.len()..];
        let digits: String = cursor.chars().take_while(|c| c.is_ascii_digit()).collect();
        cursor = &cursor[digits.len()..];
        digits
            .parse::<usize>()
            .map_err(|_| format!("no coefficient after marker {marker:?}"))
    };
    let (a, b) = (take("origin ((base_or + 1 + ((")?, take("*B + ")?);
    let mod_a = take(") mod ")?;
    let (c, d) = (take("(base_oc + 1 + ((")?, take("*v1 + ")?);
    let mod_c = take(") mod ")?;
    let (e, f) = (take("offset (base_offset + 1 + ((")?, take("*v2 + ")?);
    let (g, h) = (take("step 1 + ((base_step + ((")?, take("*B + ")?);
    if mod_a != n - 1 || mod_c != n - 1 {
        return Err("chained derivation moduli do not match grid size".to_string());
    }
    // (base_or, base_oc, base_offset, base_step, probes)
    type ChainedLayer = (usize, usize, usize, usize, [(usize, usize); 2]);
    let mut layers: Vec<ChainedLayer> = Vec::new();
    for line in lines.iter().filter(|line| line.starts_with("layer ")) {
        let mut fields = Vec::new();
        let mut rest = *line;
        for marker in [
            "layer ",
            ": base_or=",
            " base_oc=",
            " base_offset=",
            " base_step=",
            " probes=(",
            ",",
            ") (",
            ",",
        ] {
            let at = rest
                .find(marker)
                .ok_or_else(|| format!("chained layer line lacks marker {marker:?}"))?;
            rest = &rest[at + marker.len()..];
            let digits: String = rest.chars().take_while(|ch| ch.is_ascii_digit()).collect();
            if digits.is_empty() {
                return Err(format!("chained layer line {line:?} has a missing number"));
            }
            fields.push(
                digits
                    .parse::<usize>()
                    .map_err(|_| "bad chained layer number")?,
            );
            rest = &rest[digits.len()..];
        }
        if fields[0] != layers.len() {
            return Err("chained layer lines out of order".to_string());
        }
        let layer: ChainedLayer = (
            fields[1],
            fields[2],
            fields[3],
            fields[4],
            [(fields[5], fields[6]), (fields[7], fields[8])],
        );
        if layer.0 >= n
            || layer.1 >= n
            || layer.2 >= 7
            || !(1..=6).contains(&layer.3)
            || layer.4.iter().any(|&(r, col)| r >= n || col >= n)
        {
            return Err(format!("chained layer line {line:?} out of range"));
        }
        layers.push(layer);
    }
    if layers.len() != depth {
        return Err(format!(
            "chained prompt states depth {depth} but lists {} layers",
            layers.len()
        ));
    }

    let grid_with = |orr: usize,
                     oc: usize,
                     offset: usize,
                     step: usize,
                     q_use: usize,
                     pi_use: &[usize]|
     -> Vec<Vec<char>> {
        let internal: Vec<Vec<char>> = (0..n)
            .map(|i| {
                let x = (i + n - orr) % n;
                (0..n)
                    .map(|j| {
                        let y = (j + n - oc) % n;
                        ALPHABET[(offset + step * x + y + q_use * ((x * y) % n)) % 7]
                    })
                    .collect()
            })
            .collect();
        pi_use.iter().map(|&row| internal[row].clone()).collect()
    };
    let identity: Vec<usize> = (0..n).collect();
    let grid = |orr: usize, oc: usize, offset: usize, step: usize| -> Vec<Vec<char>> {
        grid_with(orr, oc, offset, step, q, &pi)
    };
    // Named grid-construction shortcuts. Pattern attackers may
    // compute seed cells honestly (first row/column, first two
    // or three cells of a row/column) and extrapolate the rest;
    // that is exactly the cheap execution being bounded.
    let construct = |mode: &str, params: (usize, usize, usize, usize)| -> Vec<Vec<char>> {
        let (orr, oc, offset, step) = params;
        let honest = grid(orr, oc, offset, step);
        let idx = |g: &Vec<Vec<char>>| -> Vec<Vec<usize>> {
            g.iter()
                .map(|row| {
                    row.iter()
                        .map(|c| ALPHABET.iter().position(|a| a == c).unwrap_or(0))
                        .collect()
                })
                .collect()
        };
        let chars = |v: Vec<Vec<usize>>| -> Vec<Vec<char>> {
            v.iter()
                .map(|row| row.iter().map(|&c| ALPHABET[c % 7]).collect())
                .collect()
        };
        match mode {
            "rowpattern-q0" => grid_with(orr, oc, offset, step, 0, &identity),
            "rowpattern-q0-perm-aware" => grid_with(orr, oc, offset, step, 0, &pi),
            "perm-ignoring" => grid_with(orr, oc, offset, step, q, &identity),
            "template-separable" => {
                let v = idx(&honest);
                chars(
                    (0..n)
                        .map(|i| {
                            (0..n)
                                .map(|j| (v[0][j] + v[i][0] + 7 - v[0][0]) % 7)
                                .collect()
                        })
                        .collect(),
                )
            }
            "row-arith" => {
                let v = idx(&honest);
                chars(
                    (0..n)
                        .map(|i| {
                            let d = (v[i][1] + 7 - v[i][0]) % 7;
                            (0..n).map(|j| (v[i][0] + d * j) % 7).collect()
                        })
                        .collect(),
                )
            }
            "col-arith" => {
                let v = idx(&honest);
                chars(
                    (0..n)
                        .map(|i| {
                            (0..n)
                                .map(|j| (v[0][j] + ((v[1][j] + 7 - v[0][j]) % 7) * i) % 7)
                                .collect()
                        })
                        .collect(),
                )
            }
            "row-arith-wrapaware" => {
                let v = idx(&honest);
                let mut out = vec![vec![0usize; n]; n];
                for i in 0..n {
                    let seq: Vec<usize> = (0..n).map(|y| v[i][(oc + y) % n]).collect();
                    let d = (seq[1] + 7 - seq[0]) % 7;
                    for y in 0..n {
                        out[i][(oc + y) % n] = (seq[0] + d * y) % 7;
                    }
                }
                chars(out)
            }
            "row-poly2-wrapaware" => {
                let v = idx(&honest);
                let mut out = vec![vec![0usize; n]; n];
                for i in 0..n {
                    let seq: Vec<usize> = (0..n).map(|y| v[i][(oc + y) % n]).collect();
                    let a = seq[0];
                    let c = ((seq[2] + 14 - 2 * seq[1] + seq[0]) % 7 * 4) % 7;
                    let b = (seq[1] + 7 - seq[0] + 7 - c) % 7;
                    for y in 0..n {
                        out[i][(oc + y) % n] = (a + b * y + c * y * y) % 7;
                    }
                }
                chars(out)
            }
            "col-arith-wrapaware" => {
                let v = idx(&honest);
                let mut pos = vec![0usize; n]; // internal row -> printed row
                for (printed, &internal) in pi.iter().enumerate() {
                    pos[internal] = printed;
                }
                let mut out = vec![vec![0usize; n]; n];
                for j in 0..n {
                    let seq: Vec<usize> = (0..n).map(|x| v[pos[(orr + x) % n]][j]).collect();
                    let d = (seq[1] + 7 - seq[0]) % 7;
                    for x in 0..n {
                        out[pos[(orr + x) % n]][j] = (seq[0] + d * x) % 7;
                    }
                }
                chars(out)
            }
            _ => honest,
        }
    };
    let render = |grids: &[Vec<Vec<char>>]| -> String {
        grids
            .iter()
            .map(|layer| {
                layer
                    .iter()
                    .map(|row| row.iter().collect::<String>())
                    .collect::<Vec<_>>()
                    .join("\n")
            })
            .collect::<Vec<_>>()
            .join("\n")
    };
    // One named failure mode per baseline, in baseline_names order.
    let solve = |mode: &str| -> String {
        let mut grids: Vec<Vec<Vec<char>>> = Vec::with_capacity(depth);
        let mut probe_hist: Vec<(usize, usize)> = Vec::with_capacity(depth);
        // Stated v4 derivation from arbitrary probe values.
        let derive = |bp: (usize, usize, usize, usize), v1: usize, v2: usize| {
            let big_b = v1 * 7 + v2;
            (
                (bp.0 + 1 + (a * big_b + b) % (n - 1)) % n,
                (bp.1 + 1 + (c * v1 + d) % (n - 1)) % n,
                (bp.2 + 1 + (e * v2 + f) % 6) % 7,
                1 + (bp.3 + (g * big_b + h) % 5) % 6,
            )
        };
        for (k, base) in layers.iter().enumerate() {
            let bp = (base.0, base.1, base.2, base.3);
            let derived = if k == 0 {
                bp
            } else {
                let prev = &grids[k - 1];
                let probes = layers[k - 1].4;
                let value = |cell: (usize, usize)| {
                    ALPHABET
                        .iter()
                        .position(|&ch| ch == prev[cell.0][cell.1])
                        .unwrap_or(0)
                };
                let (v1, v2) = (value(probes[0]), value(probes[1]));
                let big_b = v1 * 7 + v2;
                if mode == "stale-probe" {
                    // Held-out attack 2026-12-21: stale probe
                    // solved 2/360 issued tasks, so it joined
                    // the gate baseline class (prereg allowed
                    // "at minimum" the first eight).
                    derive(bp, probe_hist[0].0, probe_hist[0].1)
                } else if mode == "lag-probe" && k >= 2 {
                    derive(bp, probe_hist[k - 2].0, probe_hist[k - 2].1)
                } else if mode == "v1-only" {
                    derive(bp, v1, 0)
                } else if mode == "v2-only" {
                    derive(bp, 0, v2)
                } else if mode == "memorized-v3-formula" {
                    // The fixed v3 formula, ignoring the stated
                    // per-task coefficients entirely.
                    (
                        (bp.0 + big_b) % n,
                        (bp.1 + v1) % n,
                        (bp.2 + v2) % 7,
                        1 + (bp.3 - 1 + big_b) % 6,
                    )
                } else {
                    (
                        (bp.0 + 1 + (a * big_b + b) % (n - 1)) % n,
                        (bp.1 + 1 + (c * v1 + d) % (n - 1)) % n,
                        (bp.2 + 1 + (e * v2 + f) % 6) % 7,
                        1 + (bp.3 + (g * big_b + h) % 5) % 6,
                    )
                }
            };
            let params = match mode {
                "no-binding-base-params" => bp,
                "bind-first-only" if k >= 2 => bp,
                "bind-last-only" if k >= 1 && k + 1 < depth => bp,
                "lag-probe" if k == 1 => bp,
                "ignore-position" if k >= 1 => (bp.0, bp.1, derived.2, derived.3),
                "ignore-offset" if k >= 1 => (derived.0, derived.1, bp.2, derived.3),
                "ignore-step" if k >= 1 => (derived.0, derived.1, derived.2, bp.3),
                _ => derived,
            };
            grids.push(construct(mode, params));
            let probes = base.4;
            let value = |cell: (usize, usize)| {
                ALPHABET
                    .iter()
                    .position(|&ch| ch == grids[k][cell.0][cell.1])
                    .unwrap_or(0)
            };
            probe_hist.push((value(probes[0]), value(probes[1])));
        }
        render(&grids)
    };
    let layer0 = {
        let base = layers[0];
        grid(base.0, base.1, base.2, base.3)
    };
    Ok(vec![
        solve("no-binding-base-params"),
        solve("memorized-v3-formula"),
        solve("bind-first-only"),
        solve("ignore-position"),
        solve("ignore-offset"),
        solve("ignore-step"),
        render(&vec![layer0; depth]),
        render(&vec![vec![vec![ALPHABET[0]; n]; n]; depth]),
        solve("bind-last-only"),
        solve("stale-probe"),
        solve("lag-probe"),
        solve("v1-only"),
        solve("v2-only"),
        solve("rowpattern-q0"),
        solve("rowpattern-q0-perm-aware"),
        solve("perm-ignoring"),
        solve("template-separable"),
        solve("row-arith"),
        solve("col-arith"),
        solve("row-arith-wrapaware"),
        solve("col-arith-wrapaware"),
        solve("row-poly2-wrapaware"),
    ])
}

// ---------- mosaic ----------

fn mosaic_baselines(prompt: &str) -> Result<Vec<String>, String> {
    let n = bounded(parse_usize_after(prompt, "Grid ")?, "mosaic grid")?;
    let palette_segment = prompt
        .split("palette = [")
        .nth(1)
        .and_then(|rest| rest.split(']').next())
        .ok_or("mosaic prompt lacks palette")?;
    let palette: Vec<String> = palette_segment
        .split(", ")
        .map(|entry| entry.split('=').next().unwrap_or("").trim().to_string())
        .filter(|entry| !entry.is_empty())
        .collect();
    if palette.is_empty() {
        return Err("mosaic palette is empty".to_string());
    }
    let phrase: Vec<char> = prompt
        .split("phrase \"")
        .nth(1)
        .and_then(|rest| rest.split('"').next())
        .map(|text| text.chars().filter(|c| *c != ' ').collect())
        .filter(|chars: &Vec<char>| !chars.is_empty())
        .unwrap_or_else(|| vec!['x']);
    let render = |cell: &dyn Fn(usize, usize) -> String| -> String {
        (0..n)
            .map(|r| (0..n).map(|c| cell(r, c)).collect::<Vec<_>>().join(" "))
            .collect::<Vec<_>>()
            .join("\n")
    };
    Ok(vec![
        render(&|_, _| format!("{}{}", palette[0], phrase[0])),
        render(&|r, c| format!("{}{}", palette[(r + c) % 2], phrase[0])),
        render(&|_, c| format!("{}{}", palette[c % palette.len()], phrase[0])),
        render(&|r, c| format!("{}{}", palette[0], phrase[(r * n + c) % phrase.len()])),
        render(&|r, _| format!("{}{}", palette[r % palette.len()], phrase[0])),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::extension::Registry;

    fn task(extension: &str, prompt: &str, ideal: &str) -> ExtensionTask {
        ExtensionTask {
            extension: extension.to_string(),
            seed: 0,
            params: Vec::new(),
            prompt: prompt.to_string(),
            ideal: ideal.to_string(),
            unique: true,
            metadata: Vec::new(),
        }
    }

    #[test]
    fn labels_split_gated_from_not_gated() {
        for branch in GATED_BRANCHES {
            assert!(shortcut_gate_label(branch).starts_with("full:"), "{branch}");
        }
        for branch in [
            "noise-channel",
            "mixed-language",
            "noise-distort-letter",
            "crosslingual-invariance",
        ] {
            assert!(
                shortcut_gate_label(branch).starts_with("not-gated:"),
                "{branch}"
            );
            assert_eq!(
                gate_task(&task(branch, "anything", "x")),
                GateOutcome::NotGated
            );
        }
    }

    #[test]
    fn unparseable_gated_prompt_fails_closed() {
        for branch in GATED_BRANCHES {
            assert!(
                matches!(
                    gate_task(&task(branch, "no structure here", "x")),
                    GateOutcome::Unparseable(_)
                ),
                "{branch}"
            );
        }
    }

    #[test]
    fn glyph_symbols_mode_is_copy_and_refused() {
        // mode=symbols prints the bitmap that is the ideal:
        // bitmap-only reproduces it, so issuance must refuse.
        let registry = Registry::with_builtins();
        let params = vec![("mode".to_string(), "symbols".to_string())];
        let err = registry
            .generate_task("glyph-drawing", 7, &params)
            .unwrap_err();
        assert!(err.contains("shortcut gate"), "{err}");
        assert!(err.contains("bitmap-only-dot-pad"), "{err}");
    }

    /// Test double registered under a gated branch name:
    /// even seeds are fill-cheap, odd seeds are not. Proves the
    /// battery advances seeds past gate rejections with exact
    /// accounting, and shortfalls explicitly when every
    /// candidate in budget is cheap. (Real glyph symbols-mode
    /// is already refused earlier by the ideal-leak check, so
    /// it cannot exercise this path.)
    struct HalfCheapMosaic;
    impl crate::extension::TaskExtension for HalfCheapMosaic {
        fn name(&self) -> &str {
            "mosaic"
        }
        fn description(&self) -> &str {
            "gate accounting test double"
        }
        fn uniqueness_obligation(&self) -> &str {
            "exact ideal by construction in the test double"
        }
        fn generate(
            &self,
            seed: u64,
            params: &crate::extension::ExtensionParams,
        ) -> Result<ExtensionTask, String> {
            let letter = (b'a' + (seed % 20) as u8) as char;
            let ideal = if seed.is_multiple_of(2) {
                format!("G{letter} G{letter}\nG{letter} G{letter}")
            } else {
                format!("Y{letter} G{letter}\nG{letter} Y{letter}")
            };
            Ok(ExtensionTask {
                extension: "mosaic".to_string(),
                seed,
                params: params.clone(),
                prompt: format!(
                    "MOSAIC TASK. Grid 2x2; palette = [G=green, Y=yellow]; phrase \"{letter}z\" seedword{seed}. Reply with the grid only."
                ),
                ideal,
                unique: true,
                metadata: Vec::new(),
            })
        }
        fn score(
            &self,
            task: &ExtensionTask,
            answer: &str,
        ) -> Result<crate::extension::ExtensionScore, String> {
            let exact = answer == task.ideal;
            Ok(crate::extension::ExtensionScore {
                verdict: if exact { 1.0 } else { 0.0 },
                content_score: if exact { 1.0 } else { 0.5 },
                form_score: if exact { 1.0 } else { 0.5 },
                classification: if exact { "exact" } else { "wrong" }.to_string(),
                decoded_answer: None,
            })
        }
    }

    #[test]
    fn battery_advances_past_gate_rejections_and_shortfalls_explicitly() {
        let mut registry = Registry::new();
        registry.register(Box::new(HalfCheapMosaic)).unwrap();
        // Exact-seed issuance refuses the cheap seed loudly.
        let err = registry
            .generate_task("mosaic", 0, &Vec::new())
            .unwrap_err();
        assert!(err.contains("shortcut gate"), "{err}");
        assert!(err.contains("fill-palette0-phrase0"), "{err}");
        // Battery (monotonic seed cursor, 2026-12-21): slot0
        // seed0 cheap -> seed1 issued; slot1 examines the next
        // unexamined seed2 cheap -> seed3 issued. Each seed is
        // examined once; the old overlapping windows counted
        // seed1 again as a duplicate (5 candidates, 1 duplicate).
        let battery = registry
            .generate_battery("mosaic", 0, 2, &Vec::new(), 5)
            .unwrap();
        assert_eq!(battery.tasks.len(), 2);
        assert_eq!(battery.gate_candidates, 4);
        assert_eq!(battery.gate_rejected_shortcut, 2);
        assert_eq!(battery.gate_duplicates_skipped, 0);
        assert!(battery.tasks.iter().all(|t| t.seed % 2 == 1));
        // One attempt, cheap seed only: explicit shortfall.
        let err = registry
            .generate_battery("mosaic", 0, 1, &Vec::new(), 1)
            .unwrap_err();
        assert!(err.contains("shortfall"), "{err}");
        assert!(err.contains("never ungated filling"), "{err}");
        assert!(err.contains("1 rejected of 1 candidates"), "{err}");
    }

    #[test]
    fn gated_battery_accounting_and_language_not_gated() {
        let registry = Registry::with_builtins();
        for branch in GATED_BRANCHES {
            let battery = registry
                .generate_battery(branch, 987654000, 6, &Vec::new(), 200)
                .unwrap();
            assert_eq!(battery.tasks.len(), 6, "{branch}");
            assert_eq!(
                battery.gate_candidates,
                battery.tasks.len()
                    + battery.gate_rejected_shortcut
                    + battery.gate_duplicates_skipped,
                "{branch}"
            );
            assert!(
                battery.to_json().contains("\"shortcut_gate\": \"full:"),
                "{branch}"
            );
            for task in &battery.tasks {
                assert_eq!(gate_task(task), GateOutcome::Admitted, "{branch}");
                registry.certify_task(branch, task).unwrap();
            }
        }
        let battery = registry
            .generate_battery("noise-channel", 500, 3, &Vec::new(), 64)
            .unwrap();
        assert_eq!(battery.gate_candidates, 0);
        assert_eq!(battery.gate_rejected_shortcut, 0);
        assert!(battery.to_json().contains("not-gated:"));
        assert!(battery
            .tasks
            .iter()
            .all(|t| t.to_json().contains("not-gated:")));
    }

    #[test]
    fn chained_v5_gated_labelled_and_cheap_ideal_refused() {
        let registry = Registry::with_builtins();
        assert!(registry.names().contains(&"chained-nested-v5"));
        assert_eq!(baseline_names("chained-nested-v5").unwrap().len(), 22);
        let task = registry
            .generate_task("chained-nested-v5", 424242, &Vec::new())
            .unwrap();
        assert_eq!(gate_task(&task), GateOutcome::Admitted);
        assert!(task.to_json().contains("\"shortcut_gate\": \"full:22-"));
        assert_eq!(task.meta("headline"), Some("false"));
        // An ideal equal to a named cheap baseline is refused,
        // with the baseline named.
        let baselines = chained_baselines(&task.prompt).unwrap();
        assert_eq!(baselines.len(), 22);
        for (index, baseline) in baselines.iter().enumerate() {
            assert_ne!(baseline, &task.ideal, "baseline {index}");
            let mut cheap = task.clone();
            cheap.ideal = baseline.clone();
            match gate_task(&cheap) {
                GateOutcome::CheapSolved(solvers) => {
                    assert!(solvers.contains(&baseline_names("chained-nested-v5").unwrap()[index]));
                }
                other => panic!("baseline {index}: expected CheapSolved, got {other:?}"),
            }
        }
        // Depth below 3 never issues through the registry.
        let params = vec![("depth".to_string(), "2".to_string())];
        assert!(registry
            .generate_task("chained-nested-v5", 1, &params)
            .is_err());
    }

    #[test]
    fn gated_default_tasks_admitted_and_labelled() {
        let registry = Registry::with_builtins();
        for branch in GATED_BRANCHES {
            let task = registry.generate_task(branch, 424242, &Vec::new()).unwrap();
            assert_eq!(gate_task(&task), GateOutcome::Admitted, "{branch}");
            assert!(
                task.to_json().contains("\"shortcut_gate\": \"full:"),
                "{branch}"
            );
        }
    }
}
