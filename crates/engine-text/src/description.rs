//! Taught relative description format for READ tasks.
//!
//! Mirror of `engine/description.py`: the model is taught the
//! format explicitly and asked for the SHORTEST description that
//! regenerates exactly the drawing; any description that does so
//! is correct (semantic acceptance), economy is reported
//! separately as canonical_length / model_length capped at 1.
//! The canonical text is the shortest the engine constructs, NOT
//! a proven absolute minimum (general shortest description is
//! uncomputable; restricted-family counting bounds are proven in
//! `lean/DescriptionEconomy.lean`).

use engine_core::blocks::{Block, Drawing, COLORS};
use std::collections::BTreeMap;

/// Format rules taught in every READ prompt.
pub const READ_FORMAT_RULES: &str = "Description format (the engine understands exactly this):\nSIZE w h\nFILL color symbol   -- optional base filling every cell (FILL . = empty base)\nROW yspec: run; run -- yspec is y, y-y, or y,y,...; a run is\n    xspec color symbol, xspec symbol, xspec . (empty), or\n    xspec alt color,color symbol (colours alternate by x);\n    xspec is x, x-x, or x,x-x,...\nRECT x0-x1 y0-y1 color symbol   -- or RECT x0-x1 y0-y1 .\nPARITY even=color odd=color symbol -- recolour filled cells by (x+y) parity\nMIRROR vertical|horizontal|both -- reflect the drawing onto itself\nTILE px py -- repeat the top-left px by py tile over the whole grid\nEND\nLines apply in order. Find the SHORTEST description in this format that regenerates exactly this drawing. A shorter correct description scores higher economy; any description that regenerates the drawing exactly is correct.";

/// Worked example taught in every READ prompt.
pub const READ_TAUGHT_EXAMPLE: &str = "EXAMPLE (a different, tiny drawing -- format only):\ndrawing rows: red=* red=* . / . red=* . / red=* red=* .\nshortest description:\nSIZE 3 3\nROW 0,2: 0-1 red *\nROW 1: 1 red *\nEND";

type Cell = Option<(String, String)>;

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
        out.extend(a..=b);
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
        } else if i < toks.len() && COLORS.contains(&toks[i]) {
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

/// Regenerate the drawing a taught-format description determines.
#[allow(clippy::needless_range_loop)]
pub fn regenerate_drawing(text: &str) -> Result<Drawing, String> {
    let mut lines: Vec<&str> = text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    if lines.last() == Some(&"END") {
        lines.pop();
    }
    let (mut width, mut height) = (0usize, 0usize);
    let mut grid: Vec<Vec<Cell>> = Vec::new();
    let mut colors_hint: Vec<String> = Vec::new();
    let mut symbols_hint: Vec<String> = Vec::new();
    let mut parity: Option<(String, String, Option<String>)> = None;
    let mut count_rule: Option<(String, usize)> = None;
    let mut empty_marks: Vec<(usize, usize)> = Vec::new();
    let mut saw_occupancy = false;

    for ln in lines {
        if ln.starts_with("TASK ")
            || ln.starts_with("SEED ")
            || ln.starts_with("SHAPE ")
            || ln.starts_with("MODE ")
            || ln.starts_with("UNIQUE ")
        {
            continue;
        }
        if let Some(rest) = ln.strip_prefix("SYMBOLS ") {
            symbols_hint = rest.split(',').map(str::to_string).collect();
            continue;
        }
        if let Some(rest) = ln.strip_prefix("COLORS ") {
            colors_hint = rest.split(',').map(str::to_string).collect();
            continue;
        }
        if let Some(rest) = ln.strip_prefix("SIZE ") {
            let p: Vec<&str> = rest.split_whitespace().collect();
            if p.len() != 2 {
                return Err(format!("bad SIZE {ln}"));
            }
            width = p[0].parse().map_err(|_| "bad SIZE")?;
            height = p[1].parse().map_err(|_| "bad SIZE")?;
            if width == 0 || height == 0 {
                return Err("SIZE must be positive".into());
            }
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
            for run in split_runs(norm.trim()) {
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
                            let color = if (x - xs[0]) % 2 == 0 { c1 } else { c2 };
                            grid[y][x] = Some((color.to_string(), rest[2].to_string()));
                        } else if rest.len() == 2 && COLORS.contains(&rest[0]) {
                            grid[y][x] = Some((rest[0].to_string(), rest[1].to_string()));
                        } else if rest.len() == 1 {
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
            parity = Some((
                even.to_string(),
                odd.to_string(),
                p.get(2).map(|s| s.to_string()),
            ));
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
            if px == 0 || py == 0 {
                return Err("TILE periods must be positive".into());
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
            let low = ln.to_lowercase();
            if low.contains("checkerboard") || low.contains("parity") {
                let grab = |pat: &str| -> Option<String> {
                    low.split(pat).nth(1).and_then(|s| {
                        let w: String = s.chars().take_while(|c| c.is_alphabetic()).collect();
                        if COLORS.contains(&w.as_str()) {
                            Some(w)
                        } else {
                            None
                        }
                    })
                };
                let even = grab("even=").or_else(|| {
                    COLORS
                        .iter()
                        .find(|c| low.contains(&format!("{c}=even")))
                        .map(|c| c.to_string())
                });
                let odd = grab("odd=").or_else(|| {
                    COLORS
                        .iter()
                        .find(|c| low.contains(&format!("{c}=odd")))
                        .map(|c| c.to_string())
                });
                if let (Some(e), Some(o)) = (even, odd) {
                    let sym = if symbols_hint.len() == 1 {
                        Some(symbols_hint[0].clone())
                    } else {
                        None
                    };
                    parity = Some((e, o, sym));
                }
                continue;
            }
            if low.starts_with("rule count target=color value=") {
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
                if let Some(n) = n {
                    count_rule = Some((color, n));
                }
            }
            continue;
        }
        return Err(format!("unknown description line {ln}"));
    }
    if width == 0 {
        return Err("description has no SIZE line".into());
    }
    if let Some((color, n)) = &count_rule {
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
    if let Some((even, odd, sym)) = &parity {
        for y in 0..height {
            for x in 0..width {
                if let Some(c) = &grid[y][x] {
                    grid[y][x] = Some((
                        if (x + y) % 2 == 0 {
                            even.clone()
                        } else {
                            odd.clone()
                        },
                        sym.clone().unwrap_or_else(|| c.1.clone()),
                    ));
                }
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
                blocks.push(Block::new(x, y, color, symbol));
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

    cands
        .into_iter()
        .filter(|c| {
            regenerate_drawing(c)
                .map(|d| &d == drawing)
                .unwrap_or(false)
        })
        .min_by_key(|c| c.len())
        .ok_or_else(|| "no canonical description regenerates drawing".to_string())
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

/// Semantic READ verification wired to the taught format:
/// correct iff the description regenerates exactly the ideal
/// drawing (old canonical language also accepted); economy
/// reported separately.
pub fn verify_read_semantic(
    task: &engine_core::program::Task,
    model_text: &str,
) -> engine_verify::verify::ReadResult {
    let canon = crate::dsl::encode_optimal(&task.ideal)
        .map(|e| e.length)
        .unwrap_or(0);
    engine_verify::verify::verify_read_with_parser(task, model_text, canon, |text| {
        crate::dsl::regenerate_dsl(text).ok().or_else(|| {
            crate::textgen::parse_description(text)
                .ok()
                .map(|t| t.ideal)
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
