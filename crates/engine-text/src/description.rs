//! Taught relative description format for READ tasks.
//!
//! Mirror of `engine/description.py`: the model is taught the
//! format explicitly and asked for the SHORTEST description that
//! regenerates exactly the drawing; any description that does so
//! is correct (semantic acceptance). READ ruler v2
//! (2026-12-25): the scorer accepts exactly the taught DSL
//! grammar (`dsl::gate_read_description`), economy2 =
//! min(1.25, search_reference / model) if correct else 0,
//! gated count (economy >= tau AND length beats the declared
//! dumb-transcription length by >1%) on the discriminating
//! denominator (reference beats that dumb length by >1%), diagnostic
//! (headline=false) until the anti-cheat gate passes; old
//! economy scores are history. The reference text is the
//! shortest the engine's declared search constructs, NOT
//! a proven absolute minimum (general shortest description is
//! uncomputable; restricted-family counting bounds are proven in
//! `lean/DescriptionEconomy.lean`).

use engine_core::blocks::{is_valid_token, Block, Drawing, COLORS};
use engine_core::program::SHAPE_KINDS;
use std::collections::BTreeMap;

/// Legacy v1 internal description format (history; NOT taught
/// in READ prompts and refused on the READ path — READ teaches
/// `dsl::DSL_V2_RULES` only). Retained for internal round-trips.
pub const READ_FORMAT_RULES: &str = "Description format (the engine understands exactly this):\nSIZE w h\nFILL color symbol   -- optional base filling every cell (FILL . = empty base)\nROW yspec: run; run -- yspec is y, y-y, or y,y,...; a run is\n    xspec color symbol, xspec symbol, xspec . (empty), or\n    xspec alt color,color symbol (colours alternate by x);\n    xspec is x, x-x, or x,x-x,...\nRECT x0-x1 y0-y1 color symbol   -- or RECT x0-x1 y0-y1 .\nPARITY even=color odd=color symbol -- recolour filled cells by (x+y) parity\nMIRROR vertical|horizontal|both -- reflect the drawing onto itself\nTILE px py -- repeat the top-left px by py tile over the whole grid\nEND\nLines apply in order. Find the SHORTEST description in this format that regenerates exactly this drawing. A shorter correct description scores higher economy; any description that regenerates the drawing exactly is correct.";

/// Worked example taught in every READ prompt (taught DSL,
/// demonstrates copy-filled MIRROR semantics).
pub const READ_TAUGHT_EXAMPLE: &str = "EXAMPLE (a different, tiny drawing -- format only):\ndrawing rows: red=* red=* . / . red=* . / red=* red=* .\nshortest description:\nSIZE 3 3\nPAINT rect(0,0,1,0) red *\nPAINT rect(1,1,1,1) red *\nMIRRORY\nEND";

type Cell = Option<(String, String)>;

/// Hard cap on description grid cells (2026-12-20 audit): a
/// hand-written `SIZE 100000 100000` previously allocated the
/// grid eagerly and OOM-killed the process instead of returning
/// a clean error. Generated tasks are far below this.
pub(crate) const MAX_GRID_CELLS: usize = 1_000_000;

pub(crate) fn check_grid_size(width: usize, height: usize) -> Result<(), String> {
    if width == 0 || height == 0 {
        return Err("SIZE must be positive".into());
    }
    match width.checked_mul(height) {
        Some(n) if n <= MAX_GRID_CELLS => Ok(()),
        _ => Err(format!(
            "grid {width}x{height} exceeds the {MAX_GRID_CELLS}-cell description cap"
        )),
    }
}

pub(crate) fn check_cell_tokens(color: &str, symbol: &str) -> Result<(), String> {
    if !is_valid_token(color) {
        return Err(format!("invalid colour token {color:?}"));
    }
    if !is_valid_token(symbol) {
        return Err(format!("invalid symbol token {symbol:?}"));
    }
    Ok(())
}

/// A drawing fit for canonical/optimal encoding: positive size,
/// `cells` shape agreeing with width/height, block positions
/// agreeing with their slots, valid tokens, at least one filled
/// cell. Hand-built ragged/corrupt/empty drawings previously
/// panicked (`cell outside the grid`) or failed opaquely.
pub(crate) fn check_encodable(drawing: &Drawing) -> Result<(), String> {
    check_grid_size(drawing.width, drawing.height)?;
    if drawing.cells.len() != drawing.height
        || drawing.cells.iter().any(|row| row.len() != drawing.width)
    {
        return Err("drawing cells shape disagrees with its width/height".into());
    }
    let mut filled = 0usize;
    for (y, row) in drawing.cells.iter().enumerate() {
        for (x, cell) in row.iter().enumerate() {
            if let Some(b) = cell {
                if (b.x, b.y) != (x, y) {
                    return Err(format!("block at ({x}, {y}) reports ({}, {})", b.x, b.y));
                }
                check_cell_tokens(&b.color, &b.symbol)?;
                filled += 1;
            }
        }
    }
    if filled == 0 {
        return Err("empty drawing has no description".into());
    }
    Ok(())
}

fn parse_spec(spec: &str) -> Result<Vec<usize>, String> {
    let mut out = Vec::new();
    for part in spec.split(',') {
        let part = part.trim();
        let (a, b) = match part.split_once('-') {
            Some((a, b)) => (a.parse::<usize>(), b.parse::<usize>()),
            None => {
                let v = part.parse::<usize>();
                (v.clone(), v)
            }
        };
        let (a, b) = (
            a.map_err(|_| format!("bad spec {spec}"))?,
            b.map_err(|_| format!("bad spec {spec}"))?,
        );
        if b < a {
            return Err(format!("bad range {part}"));
        }
        // A spec like 0-100000000 previously expanded eagerly and
        // OOM-killed the process before the bounds check ran.
        if b - a >= MAX_GRID_CELLS || out.len() + (b - a + 1) > MAX_GRID_CELLS {
            return Err(format!("spec {spec} exceeds the description cap"));
        }
        out.extend(a..=b);
    }
    // Duplicated indices are duplicated ink: canonical specs
    // never repeat an index, and a repeat only pads the text.
    let mut sorted = out.clone();
    sorted.sort_unstable();
    if sorted.windows(2).any(|w| w[0] == w[1]) {
        return Err(format!("duplicate index in spec {spec}"));
    }
    Ok(out)
}

fn spec_text(idxs: &[usize]) -> String {
    if idxs.is_empty() {
        return String::new();
    }
    let mut parts = Vec::new();
    let (mut start, mut prev) = (idxs[0], idxs[0]);
    for &v in &idxs[1..] {
        if v == prev + 1 {
            prev = v;
        } else {
            parts.push(if start == prev {
                format!("{start}")
            } else {
                format!("{start}-{prev}")
            });
            start = v;
            prev = v;
        }
    }
    parts.push(if start == prev {
        format!("{start}")
    } else {
        format!("{start}-{prev}")
    });
    parts.join(",")
}

/// Split a ROW body into runs. Runs are separated by `;`, `|`,
/// or a comma that starts a new run (legacy replies); an xspec's
/// own commas are followed by digits without a following colour
/// word boundary ambiguity resolved by scanning run grammar.
fn split_runs(body: &str) -> Vec<String> {
    let toks: Vec<&str> = body.split_whitespace().collect();
    let mut runs = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        let first = toks[i].trim_end_matches([';', '|']);
        if first.is_empty() {
            i += 1;
            continue;
        }
        // xspec may be glued to previous run by comma: handled by
        // caller normalisation below.
        let mut run = first.to_string();
        i += 1;
        if i < toks.len() && (toks[i] == "alt" || toks[i] == "alternating") {
            run.push(' ');
            run.push_str(toks[i]);
            i += 1;
            if i < toks.len() {
                run.push(' ');
                run.push_str(toks[i].trim_end_matches([';', '|', ',']));
                i += 1;
            }
            if i < toks.len() {
                run.push(' ');
                run.push_str(toks[i].trim_end_matches([';', '|', ',']));
                i += 1;
            }
        } else if i < toks.len()
            && (COLORS.contains(&toks[i]) || {
                // A colour outside the default palette (the
                // taught grammar says "xspec color symbol" with
                // no palette restriction, and any valid token is
                // a usable colour) was consumed as a symbol-only
                // run, so the real symbol became a bogus xspec
                // and canonical_description failed outright on a
                // mixed crimson/red drawing. Two tokens form a
                // colour+symbol run when the second is not the
                // next run's xspec and neither is separator-
                // terminated; a digit symbol after a non-palette
                // colour stays ambiguous and is rejected.
                let t1 = toks[i];
                let xspec_like = |t: &str| {
                    let t = t.trim_end_matches([';', '|', ',']);
                    !t.is_empty()
                        && t.chars().next().is_some_and(|c| c.is_ascii_digit())
                        && t.chars()
                            .all(|c| c.is_ascii_digit() || c == ',' || c == '-')
                };
                !t1.ends_with([';', '|', ','])
                    && toks.get(i + 1).is_some_and(|t2| {
                        !t2.trim_end_matches([';', '|', ',']).is_empty() && !xspec_like(t2)
                    })
            })
        {
            run.push(' ');
            run.push_str(toks[i]);
            i += 1;
            if i < toks.len() {
                run.push(' ');
                run.push_str(toks[i].trim_end_matches([';', '|', ',']));
                i += 1;
            }
        } else if i < toks.len() {
            run.push(' ');
            run.push_str(toks[i].trim_end_matches([';', '|', ',']));
            i += 1;
        }
        runs.push(run);
    }
    runs
}

/// Recolour filled cells by (x+y) parity, in place. Applied
/// where the PARITY/RULE line sits: lines apply in order, so
/// ink written after the line keeps its own colour. The
/// previous deferred application recoloured later ink too and
/// a second PARITY silently overwrote the first.
fn apply_parity(grid: &mut [Vec<Cell>], even: &str, odd: &str, sym: Option<&str>) {
    for (y, row) in grid.iter_mut().enumerate() {
        for (x, cell) in row.iter_mut().enumerate() {
            if let Some(c) = cell {
                *cell = Some((
                    if (x + y) % 2 == 0 {
                        even.to_string()
                    } else {
                        odd.to_string()
                    },
                    sym.map(str::to_string).unwrap_or_else(|| c.1.clone()),
                ));
            }
        }
    }
}

/// Regenerate the drawing a taught-format description determines.
#[allow(clippy::needless_range_loop)]
pub fn regenerate_drawing(text: &str) -> Result<Drawing, String> {
    let mut lines: Vec<&str> = text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    // END is part of the taught grammar and must be the last
    // line: a missing END, or junk after END, previously still
    // regenerated (and scored correct) in the DSL path.
    if lines.last() == Some(&"END") {
        lines.pop();
    } else {
        return Err("description must end with an END line".into());
    }
    let (mut width, mut height) = (0usize, 0usize);
    let mut grid: Vec<Vec<Cell>> = Vec::new();
    let mut colors_hint: Vec<String> = Vec::new();
    let mut symbols_hint: Vec<String> = Vec::new();
    let mut mode: Option<String> = None;
    // Stated count rules (canonical and legacy), each validated
    // against the final drawing; a contradicting RULE line was
    // previously ignored while the answer scored correct.
    let mut count_rules: Vec<(String, String, i64, String)> = Vec::new();
    let mut legacy_count_fill: Option<(String, usize)> = None;
    let mut empty_marks: Vec<(usize, usize)> = Vec::new();
    let mut saw_occupancy = false;
    let mut seen_headers: Vec<&str> = Vec::new();
    let mut seen_rule_lines: Vec<&str> = Vec::new();

    for ln in lines {
        // TASK/SEED are engine-private bookkeeping, never part of
        // a description; header values are validated, not skipped
        // sight-unseen (bogus SHAPE/MODE/UNIQUE/RULE lines mixed
        // into a correct drawing previously still scored 1.0).
        if ln.starts_with("TASK ") || ln.starts_with("SEED ") || ln == "TASK" || ln == "SEED" {
            return Err("TASK/SEED bookkeeping is not part of a description".into());
        }
        let header = ["SHAPE ", "MODE ", "UNIQUE ", "SYMBOLS ", "COLORS "]
            .iter()
            .find(|h| ln.starts_with(**h));
        if let Some(h) = header {
            if seen_headers.contains(h) {
                return Err(format!("duplicate header line {ln}"));
            }
            seen_headers.push(h);
        }
        if let Some(rest) = ln.strip_prefix("SHAPE ") {
            if !SHAPE_KINDS.contains(&rest.trim()) {
                return Err(format!("unknown shape kind {rest:?}"));
            }
            continue;
        }
        if let Some(rest) = ln.strip_prefix("MODE ") {
            if !["constrained", "unconstrained"].contains(&rest.trim()) {
                return Err(format!("unknown symbol mode {rest:?}"));
            }
            mode = Some(rest.trim().to_string());
            continue;
        }
        if let Some(rest) = ln.strip_prefix("UNIQUE ") {
            if !["yes", "no"].contains(&rest.trim()) {
                return Err(format!("bad UNIQUE value {rest:?}"));
            }
            continue;
        }
        if let Some(rest) = ln.strip_prefix("SYMBOLS ") {
            symbols_hint = rest.split(',').map(str::to_string).collect();
            if symbols_hint.iter().any(|t| !is_valid_token(t))
                || (1..symbols_hint.len()).any(|i| symbols_hint[..i].contains(&symbols_hint[i]))
            {
                return Err(format!("bad SYMBOLS line {ln}"));
            }
            continue;
        }
        if let Some(rest) = ln.strip_prefix("COLORS ") {
            colors_hint = rest.split(',').map(str::to_string).collect();
            if colors_hint.iter().any(|t| !is_valid_token(t))
                || (1..colors_hint.len()).any(|i| colors_hint[..i].contains(&colors_hint[i]))
            {
                return Err(format!("bad COLORS line {ln}"));
            }
            continue;
        }
        if let Some(rest) = ln.strip_prefix("SIZE ") {
            let p: Vec<&str> = rest.split_whitespace().collect();
            if p.len() != 2 {
                return Err(format!("bad SIZE {ln}"));
            }
            if width != 0 {
                // A second SIZE silently reset the grid, erasing
                // every earlier line's ink from the accounting.
                return Err("duplicate SIZE line".into());
            }
            width = p[0].parse().map_err(|_| "bad SIZE")?;
            height = p[1].parse().map_err(|_| "bad SIZE")?;
            check_grid_size(width, height)?;
            grid = vec![vec![None; width]; height];
            continue;
        }
        if width == 0 {
            return Err("SIZE line must come first".into());
        }
        if let Some(rest) = ln.strip_prefix("FILL ") {
            let p: Vec<&str> = rest.split_whitespace().collect();
            if p == ["."] {
                grid = vec![vec![None; width]; height];
            } else if p.len() == 2 {
                check_cell_tokens(p[0], p[1])?;
                grid = vec![vec![Some((p[0].to_string(), p[1].to_string())); width]; height];
            } else {
                return Err(format!("bad FILL {ln}"));
            }
            saw_occupancy = true;
            continue;
        }
        if let Some(rest) = ln.strip_prefix("ROW ") {
            let (yspec, body) = rest
                .split_once(':')
                .ok_or_else(|| format!("bad ROW {ln}"))?;
            let ys = parse_spec(yspec.trim())?;
            // Normalise legacy comma-glued runs: "*,13-24" -> "* , 13-24"
            let mut norm = String::new();
            let chars: Vec<char> = body.chars().collect();
            for (i, c) in chars.iter().enumerate() {
                norm.push(*c);
                if *c == ','
                    && i + 1 < chars.len()
                    && chars[i + 1].is_ascii_digit()
                    && i > 0
                    && !chars[i - 1].is_ascii_digit()
                {
                    norm.push(' ');
                }
            }
            let runs = split_runs(norm.trim());
            if runs.is_empty() {
                return Err(format!("bad ROW {ln}"));
            }
            for run in runs {
                let toks: Vec<&str> = run.split_whitespace().collect();
                if toks.is_empty() {
                    continue;
                }
                let xs = parse_spec(toks[0])?;
                let rest = &toks[1..];
                for &y in &ys {
                    if y >= height {
                        return Err("ROW y outside grid".into());
                    }
                    for &x in &xs {
                        if x >= width {
                            return Err("run x outside grid".into());
                        }
                        if rest == ["."] {
                            grid[y][x] = None;
                            empty_marks.push((x, y));
                        } else if rest.len() == 3 && (rest[0] == "alt" || rest[0] == "alternating")
                        {
                            let (c1, c2) = rest[1].split_once(',').ok_or("bad alt colours")?;
                            check_cell_tokens(c1, rest[2])?;
                            check_cell_tokens(c2, rest[2])?;
                            let color = if (x - xs[0]) % 2 == 0 { c1 } else { c2 };
                            grid[y][x] = Some((color.to_string(), rest[2].to_string()));
                        } else if rest.len() == 2 {
                            check_cell_tokens(rest[0], rest[1])?;
                            grid[y][x] = Some((rest[0].to_string(), rest[1].to_string()));
                        } else if rest.len() == 1 {
                            if !is_valid_token(rest[0]) {
                                return Err(format!("invalid symbol token {:?}", rest[0]));
                            }
                            let color = if colors_hint.len() == 1 {
                                colors_hint[0].clone()
                            } else {
                                "?".to_string()
                            };
                            grid[y][x] = Some((color, rest[0].to_string()));
                        } else {
                            return Err(format!("bad run {run}"));
                        }
                    }
                }
                saw_occupancy = true;
            }
            continue;
        }
        if let Some(rest) = ln.strip_prefix("RECT ") {
            let p: Vec<&str> = rest.split_whitespace().collect();
            if p.len() != 3 && p.len() != 4 {
                return Err(format!("bad RECT {ln}"));
            }
            let xs = parse_spec(p[0])?;
            let ys = parse_spec(p[1])?;
            let cell: Cell = if p[2..] == ["."] {
                None
            } else {
                check_cell_tokens(p[2], p[3])?;
                Some((p[2].to_string(), p[3].to_string()))
            };
            for &y in &ys {
                for &x in &xs {
                    if x >= width || y >= height {
                        return Err("RECT outside grid".into());
                    }
                    grid[y][x] = cell.clone();
                }
            }
            saw_occupancy = true;
            continue;
        }
        if let Some(rest) = ln.strip_prefix("PARITY ") {
            let p: Vec<&str> = rest.split_whitespace().collect();
            let even = p
                .first()
                .and_then(|s| s.strip_prefix("even="))
                .ok_or("bad PARITY")?;
            let odd = p
                .get(1)
                .and_then(|s| s.strip_prefix("odd="))
                .ok_or("bad PARITY")?;
            // The taught grammar is "PARITY even=color
            // odd=color symbol": the symbol is not optional.
            if p.len() != 3 {
                return Err(format!("bad PARITY {ln}"));
            }
            check_cell_tokens(even, p[2])?;
            check_cell_tokens(odd, p[2])?;
            apply_parity(&mut grid, even, odd, Some(p[2]));
            continue;
        }
        if let Some(axis) = ln.strip_prefix("MIRROR ") {
            let axis = axis.trim();
            if !["vertical", "horizontal", "both"].contains(&axis) {
                return Err(format!("bad MIRROR {ln}"));
            }
            let src = grid.clone();
            for y in 0..height {
                for x in 0..width {
                    if src[y][x].is_none() {
                        continue;
                    }
                    if axis == "vertical" || axis == "both" {
                        grid[y][width - 1 - x] = src[y][x].clone();
                    }
                    if axis == "horizontal" || axis == "both" {
                        grid[height - 1 - y][x] = src[y][x].clone();
                    }
                    if axis == "both" {
                        grid[height - 1 - y][width - 1 - x] = src[y][x].clone();
                    }
                }
            }
            saw_occupancy = true;
            continue;
        }
        if let Some(rest) = ln.strip_prefix("TILE ") {
            let p: Vec<&str> = rest.split_whitespace().collect();
            if p.len() != 2 {
                return Err(format!("bad TILE {ln}"));
            }
            let px: usize = p[0].parse().map_err(|_| "bad TILE")?;
            let py: usize = p[1].parse().map_err(|_| "bad TILE")?;
            if px == 0 || py == 0 || px > width || py > height {
                return Err("TILE periods must be within the grid".into());
            }
            let tile: Vec<Vec<Cell>> = (0..py.min(height))
                .map(|y| (0..px.min(width)).map(|x| grid[y][x].clone()).collect())
                .collect();
            for y in 0..height {
                for x in 0..width {
                    grid[y][x] = tile[y % py][x % px].clone();
                }
            }
            saw_occupancy = true;
            continue;
        }
        if ln.starts_with("RULE ") {
            if seen_rule_lines.contains(&ln) {
                return Err(format!("duplicate RULE line {ln}"));
            }
            seen_rule_lines.push(ln);
            let low = ln.to_lowercase();
            let toks: Vec<&str> = low.split_whitespace().collect();
            if toks.len() >= 2 && (toks[1] == "checkerboard" || toks[1] == "parity") {
                // Legacy checkerboard form, exactly four tokens:
                // "RULE checkerboard even=red odd=blue" (or the
                // red=even blue=odd spelling). A garbage tail
                // was previously ignored while the recolouring
                // still applied and the answer scored correct.
                if toks.len() != 4 {
                    return Err(format!("bad RULE line {ln}"));
                }
                let side = |tok: &str, name: &str| -> Option<String> {
                    if let Some(c) = tok.strip_prefix(&format!("{name}=")) {
                        if COLORS.contains(&c) {
                            return Some(c.to_string());
                        }
                    }
                    tok.strip_suffix(&format!("={name}"))
                        .filter(|c| COLORS.contains(c))
                        .map(str::to_string)
                };
                let (even, odd) = match (side(toks[2], "even"), side(toks[3], "odd")) {
                    (Some(e), Some(o)) => (e, o),
                    _ => return Err(format!("bad RULE line {ln}")),
                };
                let sym = if symbols_hint.len() == 1 {
                    Some(symbols_hint[0].as_str())
                } else {
                    None
                };
                apply_parity(&mut grid, &even, &odd, sym);
                continue;
            }
            if low.starts_with("rule count target=color value=") && !low.contains(" op=") {
                // Legacy count form without op (means ==): it
                // can fill the complement of the empty marks,
                // and the stated count is validated against the
                // final drawing below either way.
                let color = low
                    .split("value=")
                    .nth(1)
                    .and_then(|s| s.split_whitespace().next())
                    .unwrap_or("")
                    .to_string();
                let n: Option<usize> = low
                    .split(" n=")
                    .nth(1)
                    .and_then(|s| s.split_whitespace().next())
                    .and_then(|s| s.parse().ok());
                if toks.len() != 5 || !is_valid_token(&color) {
                    return Err(format!("bad RULE line {ln}"));
                }
                match n {
                    Some(n) => {
                        count_rules.push((
                            "color".to_string(),
                            color.clone(),
                            n as i64,
                            "==".to_string(),
                        ));
                        legacy_count_fill = Some((color, n));
                    }
                    None => return Err(format!("bad RULE line {ln}")),
                }
            } else {
                // Any other RULE line must be a canonical rule;
                // nonsense RULE lines were silently skipped. A
                // canonical count rule is additionally validated
                // against the final drawing below.
                let rule = crate::textgen::parse_rule_line(ln)?;
                if rule.kind == "count" {
                    count_rules.push((
                        rule.get_opt("target").unwrap_or("").to_string(),
                        rule.get_opt("value").unwrap_or("").to_string(),
                        crate::textgen::canonical_int(rule.get_opt("n").unwrap_or("")).unwrap_or(0),
                        rule.get_opt("op").unwrap_or("").to_string(),
                    ));
                }
            }
            continue;
        }
        return Err(format!("unknown description line {ln}"));
    }
    if width == 0 {
        return Err("description has no SIZE line".into());
    }
    if let Some((color, n)) = &legacy_count_fill {
        if !empty_marks.is_empty()
            && grid.iter().flatten().all(|c| c.is_none())
            && *n == width * height - empty_marks.len()
            && symbols_hint.len() == 1
        {
            for y in 0..height {
                for x in 0..width {
                    if !empty_marks.contains(&(x, y)) {
                        grid[y][x] = Some((color.clone(), symbols_hint[0].clone()));
                    }
                }
            }
        }
    }
    // Stated count rules must hold on the drawing they
    // accompany; a contradicting RULE line mixed into a correct
    // drawing previously still scored 1.0.
    for (target, value, n, op) in &count_rules {
        let held = grid
            .iter()
            .flatten()
            .filter_map(|c| c.as_ref())
            .filter(|(color, symbol)| {
                if target == "color" {
                    color == value
                } else {
                    symbol == value
                }
            })
            .count() as i64;
        let holds = match op.as_str() {
            "==" => held == *n,
            ">=" => held >= *n,
            "<=" => held <= *n,
            _ => false,
        };
        if !holds {
            return Err(format!(
                "RULE count target={target} value={value} n={n} op={op} contradicts the drawing"
            ));
        }
    }
    // Declared alphabets must cover the ink: COLORS blue /
    // SYMBOLS # headers over red * ink previously scored
    // correct. (Unconstrained mode does not restrict symbols.)
    if !colors_hint.is_empty() {
        for (color, _) in grid.iter().flatten().filter_map(|c| c.as_ref()) {
            if color != "?" && !colors_hint.contains(color) {
                return Err(format!("ink colour {color:?} is not in COLORS"));
            }
        }
    }
    if mode.as_deref() == Some("constrained") && !symbols_hint.is_empty() {
        for (_, symbol) in grid.iter().flatten().filter_map(|c| c.as_ref()) {
            if !symbols_hint.contains(symbol) {
                return Err(format!("ink symbol {symbol:?} is not in SYMBOLS"));
            }
        }
    }
    if !saw_occupancy {
        return Err("description does not determine occupancy".into());
    }
    let mut blocks = Vec::new();
    for (y, row) in grid.iter().enumerate() {
        for (x, c) in row.iter().enumerate() {
            if let Some((color, symbol)) = c {
                if color == "?" {
                    return Err("symbol-only runs without a colour rule".into());
                }
                blocks.push(Block::try_new(x, y, color.clone(), symbol.clone())?);
            }
        }
    }
    if blocks.is_empty() {
        return Err("description describes an empty drawing".into());
    }
    Drawing::try_from_cells(width, height, blocks)
}

fn cells(drawing: &Drawing) -> Vec<Vec<Cell>> {
    (0..drawing.height)
        .map(|y| {
            (0..drawing.width)
                .map(|x| {
                    drawing
                        .at(x, y)
                        .map(|b| (b.color.clone(), b.symbol.clone()))
                })
                .collect()
        })
        .collect()
}

fn grouped_rows(grid: &[Vec<Cell>]) -> Vec<String> {
    let mut groups: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut order: Vec<String> = Vec::new();
    for (y, row) in grid.iter().enumerate() {
        let mut by: BTreeMap<(String, String), Vec<usize>> = BTreeMap::new();
        let mut corder: Vec<(String, String)> = Vec::new();
        for (x, c) in row.iter().enumerate() {
            if let Some(c) = c {
                if !by.contains_key(c) {
                    corder.push(c.clone());
                }
                by.entry(c.clone()).or_default().push(x);
            }
        }
        if corder.is_empty() {
            continue;
        }
        let text = corder
            .iter()
            .map(|c| format!("{} {} {}", spec_text(&by[c]), c.0, c.1))
            .collect::<Vec<_>>()
            .join("; ");
        if !groups.contains_key(&text) {
            order.push(text.clone());
        }
        groups.entry(text).or_default().push(y);
    }
    order
        .iter()
        .map(|t| format!("ROW {}: {}", spec_text(&groups[t]), t))
        .collect()
}

/// Shortest engine-constructed description (relative reference,
/// not a proven absolute minimum), verified to regenerate.
#[allow(clippy::needless_range_loop)]
pub fn canonical_description(drawing: &Drawing) -> Result<String, String> {
    check_encodable(drawing)?;
    let (w, h) = (drawing.width, drawing.height);
    let grid = cells(drawing);
    let head = format!("SIZE {w} {h}");
    let mut cands: Vec<String> = Vec::new();
    let mut add = |lines: Vec<String>| {
        cands.push(format!("{}\n{}\nEND", head, lines.join("\n")));
    };
    add(grouped_rows(&grid));

    // Fill dominant + deviations.
    let mut counts: BTreeMap<Option<(String, String)>, usize> = BTreeMap::new();
    for c in grid.iter().flatten() {
        *counts.entry(c.clone()).or_default() += 1;
    }
    let base = counts
        .iter()
        .max_by_key(|(_, n)| **n)
        .map(|(c, _)| c.clone());
    if let Some(base) = base {
        let mut lines = vec![match &base {
            Some((c, s)) => format!("FILL {c} {s}"),
            None => "FILL .".to_string(),
        }];
        let dev: Vec<Vec<Cell>> = grid
            .iter()
            .map(|row| {
                row.iter()
                    .map(|c| {
                        if c == &base {
                            None
                        } else if c.is_some() {
                            c.clone()
                        } else {
                            Some((".".to_string(), ".".to_string()))
                        }
                    })
                    .collect()
            })
            .collect();
        let mut groups: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut order: Vec<String> = Vec::new();
        for (y, row) in dev.iter().enumerate() {
            let mut by: BTreeMap<(String, String), Vec<usize>> = BTreeMap::new();
            for (x, c) in row.iter().enumerate() {
                if let Some(c) = c {
                    by.entry(c.clone()).or_default().push(x);
                }
            }
            if by.is_empty() {
                continue;
            }
            let text = by
                .iter()
                .map(|(c, xs)| {
                    if c.0 == "." {
                        format!("{} .", spec_text(xs))
                    } else {
                        format!("{} {} {}", spec_text(xs), c.0, c.1)
                    }
                })
                .collect::<Vec<_>>()
                .join("; ");
            if !groups.contains_key(&text) {
                order.push(text.clone());
            }
            groups.entry(text).or_default().push(y);
        }
        lines.extend(
            order
                .iter()
                .map(|t| format!("ROW {}: {}", spec_text(&groups[t]), t)),
        );
        add(lines);
    }

    // Occupancy + parity.
    let filled: Vec<&(String, String)> = grid.iter().flatten().filter_map(|c| c.as_ref()).collect();
    if !filled.is_empty() && filled.iter().all(|c| c.1 == filled[0].1) {
        let sym = filled[0].1.clone();
        let mut evens: Vec<String> = Vec::new();
        let mut odds: Vec<String> = Vec::new();
        for y in 0..h {
            for x in 0..w {
                if let Some(c) = &grid[y][x] {
                    let v = if (x + y) % 2 == 0 {
                        &mut evens
                    } else {
                        &mut odds
                    };
                    if !v.contains(&c.0) {
                        v.push(c.0.clone());
                    }
                }
            }
        }
        if evens.len() == 1 && odds.len() == 1 {
            let mut groups: BTreeMap<String, Vec<usize>> = BTreeMap::new();
            let mut order: Vec<String> = Vec::new();
            for (y, row) in grid.iter().enumerate() {
                let xs: Vec<usize> = row
                    .iter()
                    .enumerate()
                    .filter(|(_, c)| c.is_some())
                    .map(|(x, _)| x)
                    .collect();
                if xs.is_empty() {
                    continue;
                }
                let text = format!("{} {}", spec_text(&xs), sym);
                if !groups.contains_key(&text) {
                    order.push(text.clone());
                }
                groups.entry(text).or_default().push(y);
            }
            let mut lines: Vec<String> = order
                .iter()
                .map(|t| format!("ROW {}: {}", spec_text(&groups[t]), t))
                .collect();
            lines.push(format!("PARITY even={} odd={} {}", evens[0], odds[0], sym));
            add(lines);
        }
    }

    // Mirror domains.
    for (axis, dw, dh) in [
        ("vertical", w.div_ceil(2), h),
        ("horizontal", w, h.div_ceil(2)),
        ("both", w.div_ceil(2), h.div_ceil(2)),
    ] {
        let ok = (0..h).all(|y| {
            (0..w).all(|x| {
                let mx = if axis == "vertical" || axis == "both" {
                    w - 1 - x
                } else {
                    x
                };
                let my = if axis == "horizontal" || axis == "both" {
                    h - 1 - y
                } else {
                    y
                };
                grid[y][x] == grid[my][mx]
            })
        });
        if ok {
            let sub: Vec<Vec<Cell>> = grid[..dh].iter().map(|r| r[..dw].to_vec()).collect();
            let mut lines = grouped_rows(&sub);
            lines.push(format!("MIRROR {axis}"));
            add(lines);
        }
    }

    // Tiling.
    'tile: for py in 1..h {
        if (0..h).all(|y| grid[y] == grid[y % py]) {
            for px in 1..w {
                if (0..h).all(|y| (0..w).all(|x| grid[y][x] == grid[y][x % px])) {
                    let sub: Vec<Vec<Cell>> = grid[..py].iter().map(|r| r[..px].to_vec()).collect();
                    let mut lines = grouped_rows(&sub);
                    lines.push(format!("TILE {px} {py}"));
                    add(lines);
                    break 'tile;
                }
            }
        }
    }

    let best = cands
        .into_iter()
        .filter(|c| {
            regenerate_drawing(c)
                .map(|d| &d == drawing)
                .unwrap_or(false)
        })
        .min_by_key(|c| c.len());
    if let Some(best) = best {
        return Ok(best);
    }
    // Fallback only when no candidate above regenerates (e.g. a
    // colour literally named "alt", which ROW grammar reads as
    // the alternating keyword): one RECT per horizontal run
    // always regenerates for valid tokens. Existing canonical
    // outputs are untouched, since this runs only on failure.
    let mut lines = Vec::new();
    for (y, row) in grid.iter().enumerate() {
        let mut x = 0;
        while x < w {
            match &row[x] {
                None => x += 1,
                Some(cell) => {
                    let x0 = x;
                    while x + 1 < w && row[x + 1].as_ref() == Some(cell) {
                        x += 1;
                    }
                    lines.push(format!(
                        "RECT {} {} {} {}",
                        spec_text(&(x0..=x).collect::<Vec<_>>()),
                        y,
                        cell.0,
                        cell.1
                    ));
                    x += 1;
                }
            }
        }
    }
    let text = format!("{}\n{}\nEND", head, lines.join("\n"));
    if regenerate_drawing(&text)
        .map(|d| &d == drawing)
        .unwrap_or(false)
    {
        Ok(text)
    } else {
        Err("no canonical description regenerates drawing".to_string())
    }
}

/// Normalised canonical length (whitespace collapsed, as Python).
pub fn canonical_length(drawing: &Drawing) -> Result<usize, String> {
    Ok(canonical_description(drawing)?
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .chars()
        .count())
}

/// READ ruler-v2 score: verdict / partial content / form /
/// economy2 from one re-score function shared with the
/// leaderboard official-batch validator.
#[derive(Clone, Debug, PartialEq)]
pub struct ReadRulerV2Score {
    /// Exact regeneration verdict.
    pub correct: bool,
    /// Mismatched cells / total cells (1.0 on grammar/size failure).
    pub content_error: f64,
    /// 1.0 on grammar/size failure, else 0.0.
    pub form_error: f64,
    /// min(1.25, reference/model) if correct else 0.
    pub economy: f64,
    /// Search-reference length (declared space, not proven optimum).
    pub reference_length: usize,
    /// Normalised model length; every submitted line counts
    /// (no TASK/SEED stripping).
    pub model_length: usize,
    /// Shortest declared dumb-transcription length; gated
    /// requires beating it by >1% (semantic anti-transcription
    /// margin, BLUE D 2026-12-28).
    pub dumb_length: usize,
    /// Gated compression-evidence verdict (diagnostic).
    pub gated: bool,
    /// Whether this task is in the discriminating denominator.
    pub discriminating: bool,
    /// Human-readable issues.
    pub issues: Vec<String>,
}

/// Score one READ answer under ruler v2: taught-grammar gate
/// and fixed-mirror regeneration only. No exact-match shortcut
/// against the task's internal description and no TASK/SEED
/// stripping — untaught text is refused, never repaired.
pub fn score_read_ruler_v2(
    task: &engine_core::program::Task,
    model_text: &str,
) -> ReadRulerV2Score {
    let model_length = crate::dsl::read_norm_len(model_text);
    let reference_length = crate::dsl::encode_optimal(&task.ideal)
        .map(|e| e.length)
        .unwrap_or(0);
    let dumb_length = if task.ideal.n_filled() == 0 {
        0
    } else {
        crate::dsl::read_dumb_transcription_len(&task.ideal)
    };
    let discriminating = reference_length > 0
        && dumb_length > 0
        && reference_length.saturating_mul(100) < dumb_length.saturating_mul(99);
    let fail = |issues: Vec<String>| ReadRulerV2Score {
        correct: false,
        content_error: 1.0,
        form_error: 1.0,
        economy: 0.0,
        reference_length,
        model_length,
        dumb_length,
        gated: false,
        discriminating,
        issues,
    };
    if task.ideal.n_filled() == 0 {
        return fail(vec!["ideal drawing is empty; nothing to read".into()]);
    }
    let drawing = match crate::dsl::regenerate_read(model_text) {
        Ok(d) => d,
        Err(e) => return fail(vec![format!("taught-grammar gate: {e}")]),
    };
    if drawing.width != task.ideal.width || drawing.height != task.ideal.height {
        return fail(vec![format!(
            "size mismatch: description is {}x{}, drawing is {}x{}",
            drawing.width, drawing.height, task.ideal.width, task.ideal.height
        )]);
    }
    let total = (task.ideal.width * task.ideal.height) as f64;
    let mismatched = (0..task.ideal.height)
        .map(|y| {
            (0..task.ideal.width)
                .filter(|&x| drawing.at(x, y) != task.ideal.at(x, y))
                .count()
        })
        .sum::<usize>() as f64;
    let content_error = if total > 0.0 { mismatched / total } else { 1.0 };
    let correct = mismatched == 0.0;
    let economy = crate::dsl::read_economy(correct, reference_length, model_length);
    ReadRulerV2Score {
        correct,
        content_error,
        form_error: 0.0,
        economy,
        reference_length,
        model_length,
        dumb_length,
        gated: crate::dsl::read_gated(
            correct,
            economy,
            task.ideal.width,
            task.ideal.height,
            model_text,
            model_length,
            dumb_length,
        ),
        discriminating,
        issues: if correct {
            Vec::new()
        } else {
            vec![format!(
                "{mismatched:.0} of {total:.0} cells differ from the drawing"
            )]
        },
    }
}

/// Semantic READ verification (ruler v2): correct iff the
/// taught-grammar description regenerates exactly the ideal
/// drawing; economy2 reported separately. Old economy scores
/// are history, not comparable.
pub fn verify_read_semantic(
    task: &engine_core::program::Task,
    model_text: &str,
) -> engine_verify::verify::ReadResult {
    let score = score_read_ruler_v2(task, model_text);
    engine_verify::verify::ReadResult {
        result: if score.correct { 1.0 } else { 0.0 },
        correct: score.correct,
        issues: score.issues,
        reference_length: score.reference_length,
        model_length: score.model_length,
        economy: score.economy,
        canonical_length: score.reference_length,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn read_transcription_evasion_not_gated() {
        // BLUE D 2026-12-28 flip test: fill+deviation
        // transcription whose first rect is respelled line(...)
        // (same cells, same length) evaded the syntactic
        // transcription-shape detector and passed the gated
        // economy count on a discriminating task (economy
        // 0.890 >= tau 0.85). Gated must be semantic: a
        // transcription-length answer is not compression
        // evidence whatever primitives spell it.
        use engine_core::program::{Rule, Task};
        let filled = [
            (0, 0),
            (1, 0),
            (2, 0),
            (3, 0),
            (4, 0),
            (0, 1),
            (2, 1),
            (4, 1),
            (1, 2),
            (2, 2),
            (3, 2),
            (1, 3),
            (2, 3),
            (3, 3),
            (0, 4),
            (1, 4),
            (2, 4),
            (3, 4),
            (4, 4),
        ];
        let ideal = Drawing::from_cells(
            5,
            5,
            filled.iter().map(|&(x, y)| Block::new(x, y, "blue", "-")),
        );
        let task = Task::new(
            "read-evasion",
            1,
            5,
            5,
            // Hand-built symmetric drawing; "symmetry" is not a
            // SHAPE_KINDS entry (Task::new panics on it), and the
            // READ scorer does not read shape_kind.
            "irregular",
            "constrained",
            vec!["-".into()],
            vec!["blue".into()],
            vec![Rule::from_pairs(
                "count",
                &[
                    ("target", "color"),
                    ("value", "blue"),
                    ("n", "19"),
                    ("op", "=="),
                ],
            )],
            ideal,
        );
        let fd = "SIZE 5 5\nFILL blue -\nPAINT union(union(union(rect(1,1,1,1),rect(3,1,3,1)),rect(0,2,0,3)),rect(4,2,4,3)) .\nEND";
        let swapped = fd.replacen("rect(1,1,1,1)", "line(1,1,1,1)", 1);
        let ident = fd.replace("\nEND", "\nTILE 5 5\nEND");
        for ans in [fd, &swapped, &ident] {
            let s = score_read_ruler_v2(&task, ans);
            assert!(s.correct, "{ans}");
            assert!(!s.gated, "transcription gated: {ans} economy {}", s.economy);
        }
        // BLUE D2: with the widened mechanical class this 5x5
        // task is no longer discriminating (the reference no
        // longer beats declared mechanical search by >1%), so
        // even the honest reference does not gate here; the
        // honest-gates control is the bands task in
        // read_mechanical_search_spellings_not_gated.
        let honest = crate::dsl::encode_optimal(&task.ideal).unwrap().text;
        let s = score_read_ruler_v2(&task, &honest);
        assert!(s.correct && !s.gated, "{s:?}");
    }

    #[test]
    fn read_mechanical_search_spellings_not_gated() {
        // BLUE D2 2026-12-28 flip test: a TILE + deviation
        // spelling is mechanical search, not compression
        // insight. Before the dumb class covered near-fold /
        // region-algebra / greedy-dictionary spellings it gated
        // (red: TILE/MIRROR+deviation 60/166, dictionary
        // 26/166, best-of-all 84/166); now the dumb length is
        // the semantic minimum over that class, so it cannot
        // beat the dumb length and must not gate. An honest
        // exact-rule description still gates.
        use engine_core::program::{Rule, Task};
        let mk_task = |id: &str, w: usize, h: usize, ideal: Drawing| {
            Task::new(
                id,
                1,
                w,
                h,
                "irregular",
                "constrained",
                vec!["*".into(), "#".into()],
                vec!["red".into(), "blue".into()],
                vec![Rule::from_pairs(
                    "count",
                    &[
                        ("target", "color"),
                        ("value", "red"),
                        ("n", "1"),
                        ("op", ">="),
                    ],
                )],
                ideal,
            )
        };
        // 3x3 X tile repeated over 9x9, one blue deviation.
        let mut blocks = Vec::new();
        for y in 0..9 {
            for x in 0..9 {
                if (x % 3, y % 3) == (2, 2) && (x, y) == (8, 8) {
                    blocks.push(Block::new(x, y, "blue", "#"));
                } else if (x % 3 == y % 3) || (x % 3 + y % 3 == 2) {
                    blocks.push(Block::new(x, y, "red", "*"));
                }
            }
        }
        let ideal = Drawing::from_cells(9, 9, blocks);
        let task = mk_task("read-tile-deviation", 9, 9, ideal);
        let tile_spelling = "SIZE 9 9\nPAINT union(union(union(union(rect(0,0,0,0),rect(2,0,2,0)),rect(1,1,1,1)),rect(0,2,0,2)),rect(2,2,2,2)) red *\nTILE 3 3\nPAINT rect(8,8,8,8) blue #\nEND";
        let s = score_read_ruler_v2(&task, tile_spelling);
        assert!(s.correct, "{s:?}");
        assert!(
            s.model_length >= s.dumb_length,
            "dumb {} above TILE spelling {}",
            s.dumb_length,
            s.model_length
        );
        assert!(!s.gated, "TILE+deviation gated: {s:?}");
        // Subset region-dictionary spelling (circle + steps
        // union, red's dictionary class) must not gate either:
        // the dumb length covers that search.
        let dict_spelling =
            "SIZE 13 13\nPAINT union(circle(4,4,3),steps(8,8,1,1,4)) red *\nEND";
        let ideal = crate::dsl::regenerate_read(dict_spelling).unwrap();
        let task = mk_task("read-dict-spelling", 13, 13, ideal);
        let s = score_read_ruler_v2(&task, dict_spelling);
        assert!(s.correct, "{s:?}");
        assert!(
            s.model_length >= s.dumb_length,
            "dumb {} above dictionary spelling {}",
            s.dumb_length,
            s.model_length
        );
        assert!(!s.gated, "dictionary spelling gated: {s:?}");
        // Honest exact rule (bands period 7, outside the
        // mechanical dictionary's period range) still gates.
        let ideal = crate::dsl::regenerate_read("SIZE 21 13\nPAINT bands(x,7,0) red *\nEND")
            .unwrap();
        let task = mk_task("read-honest-bands", 21, 13, ideal);
        let s = score_read_ruler_v2(&task, "SIZE 21 13\nPAINT bands(x,7,0) red *\nEND");
        assert!(s.correct && s.discriminating && s.gated, "{s:?}");
    }

    #[test]
    fn regenerate_and_canonical() {
        let d = regenerate_drawing("SIZE 4 3\nFILL red *\nROW 1: 1-2 .\nEND").unwrap();
        assert_eq!(d.n_filled(), 10);
        let canon = canonical_description(&d).unwrap();
        assert_eq!(regenerate_drawing(&canon).unwrap(), d);
        assert!(regenerate_drawing(
            "SIZE 5 5\nSHAPE skyline\nRULE checkerboard even=red odd=blue\nEND"
        )
        .is_err());
    }

    #[test]
    fn adversarial_descriptions_rejected_not_scored_or_panicking() {
        // 2026-12-20 audit: each of these previously regenerated
        // the exact drawing (scoring READ 1.0) or panicked/OOMed.
        for text in [
            "SIZE 2 2\nROW 0: 0-1 red *",                                 // no END
            "SIZE 2 2\nROW 0: 0-1 red *\nEND\nGARBAGE",                   // junk after END
            "SIZE 9 9\nROW 0: 0 blue #\nSIZE 2 2\nROW 0: 0-1 red *\nEND", // dup SIZE
            "TASK T1\nSIZE 2 2\nROW 0: 0-1 red *\nEND",                   // bookkeeping
            "SEED 7\nSIZE 2 2\nROW 0: 0-1 red *\nEND",
            "SIZE 2 2\nSHAPE whatever\nROW 0: 0-1 red *\nEND",
            "SIZE 2 2\nMODE x\nROW 0: 0-1 red *\nEND",
            "SIZE 2 2\nUNIQUE maybe\nROW 0: 0-1 red *\nEND",
            "SIZE 2 2\nRULE nonsense here\nROW 0: 0-1 red *\nEND",
            "SIZE 2 2\nSYMBOLS *\nSYMBOLS #\nROW 0: 0-1 red *\nEND",
            "SIZE 2 2\nFILL red,blue *\nEND", // corrupt colour
            "SIZE 2 2\nFILL red =\nEND",      // corrupt symbol
            "SIZE 2 2\nROW 0: 0 red =\nEND",
            "SIZE 2 2\nROW 0: 0-1 alt red,blue= *\nEND",
            "SIZE 2 2\nRECT 0 0 red,blue *\nEND",
            "SIZE 2 2\nFILL red *\nPARITY even=red,blue odd=blue *\nEND",
            "SIZE 100000 100000\nROW 0: 0 red *\nEND", // huge grid
            "SIZE 2 2\nROW 0: 0-100000000 red *\nEND", // huge spec
            "SIZE 2 2\nROW 0,0: 0-1 red *\nEND",       // duplicated index
            "SIZE 2 2\nROW 0: 0 red *\nTILE 100 100\nEND", // tile outside grid
        ] {
            assert!(regenerate_drawing(text).is_err(), "{text:?}");
        }
        // Exact ideal stays exact.
        let d = regenerate_drawing("SIZE 2 2\nROW 0: 0-1 red *\nEND").unwrap();
        assert_eq!(d.n_filled(), 2);
        // Ragged/corrupt/empty drawings: clean Err, no panic.
        let ragged = Drawing {
            width: 3,
            height: 2,
            cells: vec![vec![None], vec![None, None, None]],
        };
        assert!(canonical_description(&ragged).is_err());
        let empty = Drawing {
            width: 2,
            height: 2,
            cells: vec![vec![None, None], vec![None, None]],
        };
        assert!(canonical_description(&empty).is_err());
    }

    #[test]
    fn read_empty_ideal_empty_answer_does_not_win() {
        use engine_core::program::{Rule, Task};
        // Task::new itself rejects an empty ideal; only a
        // hand-mutated task can carry one.
        let ideal = Drawing::from_cells(2, 2, [Block::new(0, 0, "red", "*")]);
        let mut task = Task::new(
            "T",
            1,
            2,
            2,
            "line",
            "constrained",
            vec!["*".into()],
            vec!["red".into()],
            vec![Rule::from_pairs(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "0"),
                    ("op", "=="),
                ],
            )],
            ideal,
        );
        task.ideal = Drawing {
            width: 2,
            height: 2,
            cells: vec![vec![None, None], vec![None, None]],
        };
        task.description = String::new();
        for answer in ["", "SIZE 2 2\nFILL .\nEND"] {
            let r = verify_read_semantic(&task, answer);
            assert_eq!(r.result, 0.0, "{answer:?}");
            assert!(!r.correct);
        }
    }

    #[test]
    fn parity_order_headers_and_rule_truth() {
        // 2026-12-20 second audit. PARITY applies where it
        // sits: ink after it keeps its own colour (deferred
        // application previously recoloured it to green).
        let d = regenerate_drawing(
            "SIZE 2 1\nFILL red *\nPARITY even=green odd=green *\nROW 0: 0 blue #\nEND",
        )
        .unwrap();
        assert_eq!(d.rows_as_text(), vec!["blue=#,green=*".to_string()]);
        // A second PARITY recolours again instead of the first
        // being silently overwritten before either applied.
        let d = regenerate_drawing(
            "SIZE 2 1\nFILL red *\nPARITY even=green odd=green *\nROW 0: 0 blue #\nPARITY even=yellow odd=yellow o\nEND",
        )
        .unwrap();
        assert_eq!(d.rows_as_text(), vec!["yellow=o,yellow=o".to_string()]);
        for text in [
            // PARITY without its taught symbol
            "SIZE 2 1\nFILL red *\nPARITY even=green odd=blue\nEND",
            // checkerboard RULE with a garbage tail
            "SIZE 2 1\nFILL red *\nRULE checkerboard even=green odd=blue GARBAGE GARBAGE\nEND",
            // canonical and legacy count rules contradicting ink
            "SIZE 2 2\nROW 0: 0-1 red *\nRULE count target=color value=blue n=99 op===\nEND",
            "SIZE 2 2\nROW 0: 0-1 red *\nRULE count target=color value=blue n=99\nEND",
            // duplicated RULE directive
            "SIZE 2 2\nROW 0: 0-1 red *\nRULE count target=color value=red n=2 op===\nRULE count target=color value=red n=2 op===\nEND",
            // headers contradicting the ink / duplicated entries
            "SIZE 2 2\nMODE constrained\nSYMBOLS #\nCOLORS blue\nROW 0: 0-1 red *\nEND",
            "SIZE 2 2\nSYMBOLS *,*\nCOLORS red,red\nROW 0: 0-1 red *\nEND",
        ] {
            assert!(regenerate_drawing(text).is_err(), "{text:?}");
        }
        // A true count rule and covering headers still pass.
        assert!(regenerate_drawing(
            "SIZE 2 2\nMODE constrained\nSYMBOLS *\nCOLORS red\nROW 0: 0-1 red *\nRULE count target=color value=red n=2 op===\nEND"
        )
        .is_ok());
        // Non-palette colour in ROW (taught grammar) and a
        // colour named "alt" both canonicalise and round-trip.
        let d = regenerate_drawing("SIZE 2 2\nROW 0: 0 crimson *; 1 red #\nEND").unwrap();
        assert_eq!(d.n_filled(), 2);
        let mixed = Drawing::from_cells(
            2,
            2,
            [
                Block::new(0, 0, "crimson", "*"),
                Block::new(1, 0, "red", "#"),
            ],
        );
        let canon = canonical_description(&mixed).unwrap();
        assert_eq!(regenerate_drawing(&canon).unwrap(), mixed);
        let alt = Drawing::from_cells(
            2,
            2,
            [Block::new(0, 0, "alt", "*"), Block::new(1, 0, "red", "#")],
        );
        let canon = canonical_description(&alt).unwrap();
        assert_eq!(regenerate_drawing(&canon).unwrap(), alt);
    }
}
