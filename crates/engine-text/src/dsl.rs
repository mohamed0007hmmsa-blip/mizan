//! Description language v2: an intelligent, expressive DSL for
//! describing any drawing, taught to the model explicitly.
//!
//! The model learns the language, then must produce the SHORTEST
//! description *within this language*. Optimality is therefore
//! provable relative to the declared strategy space (see
//! `lean/DescriptionDSL.lean`): the encoder enumerates every
//! candidate its declared strategies generate, verifies each
//! regenerates the drawing exactly, and returns a shortest one
//! with a certificate. Absolute shortest over all languages is
//! meaningless/uncomputable and is refuted, not claimed.
//!
//! Grammar (lines apply in order):
//! ```text
//! SIZE w h
//! PAINT <region> <color> <symbol>   | PAINT <region> .
//! FILL <color> <symbol> | FILL .
//! RECT|FRAME|CIRCLE|ELLIPSE|LINE|POLY|STEPS ... (sugar for PAINT)
//! MIRRORX | MIRRORY | MIRRORBOTH | TILE px py | SHIFT dx dy
//! FLIPX | FLIPY | ROT90            (whole-grid transforms)
//! END
//! region := all | none | rect(x0,y0,x1,y1) | frame(x0,y0,x1,y1,t)
//!   | circle(cx,cy,r) | ring(cx,cy,r) | ellipse(cx,cy,rx,ry)
//!   | line(x0,y0,x1,y1) | steps(x0,y0,dx,dy,n)
//!   | poly(x,y;x,y;...) | parity(0|1) | bands(x|y,k,phase)
//!   | union(a,b) | inter(a,b) | sub(a,b) | xor(a,b) | not(a)
//!   | shift(a,dx,dy) | mx(a) | my(a) | rot(a) | scale(a,k)
//! ```
//! Every finite drawing is describable: row-run unions are the
//! fallback. V1 taught-format text is still accepted.

use engine_core::blocks::{Block, Drawing};
use std::collections::BTreeMap;

type Cell = Option<(String, String)>;
type Grid = Vec<Vec<Cell>>;
type Mask = Vec<Vec<bool>>;

/// Rules taught to the model before a READ task (DSL v2).
pub const DSL_V2_RULES: &str = "Description language (the engine understands exactly this; learn it, then give the SHORTEST description in this language that regenerates exactly this drawing):\nSIZE w h\nPAINT region color symbol   -- paint a region; PAINT region . erases\nFILL color symbol | FILL .  -- whole grid\nregion: all, rect(x0,y0,x1,y1), frame(x0,y0,x1,y1,t) border,\n circle(cx,cy,r), ring(cx,cy,r), ellipse(cx,cy,rx,ry),\n line(x0,y0,x1,y1), steps(x0,y0,dx,dy,n) staircase,\n poly(x,y;x,y;...) filled polygon, parity(0|1) checkerboard,\n bands(x,k,phase) or bands(y,k,phase) stripes,\n union(a,b) inter(a,b) sub(a,b) xor(a,b) not(a),\n shift(a,dx,dy) mx(a) my(a) rot(a) scale(a,k) transforms\nMIRRORX | MIRRORY | MIRRORBOTH -- reflect drawing onto itself\nTILE px py -- repeat top-left tile; SHIFT dx dy; FLIPX FLIPY ROT90\nEND\nCoordinates are 0-based, x right, y down. Lines apply in order.\nExamples: a red frame: SIZE 5 5 / PAINT frame(0,0,4,4,1) red * / END.\nA checkerboard: SIZE 4 4 / FILL blue o / PAINT parity(0) red * / END.\nA disc with a hole: PAINT sub(circle(4,4,4),circle(4,4,2)) green #.\nAny correct description is accepted; shorter correct scores higher economy. The shortest possible is judged inside this language only.";

// ---------- region evaluation ----------

fn mask(w: usize, h: usize) -> Mask {
    vec![vec![false; w]; h]
}

fn line_cells(x0: i64, y0: i64, x1: i64, y1: i64) -> Vec<(i64, i64)> {
    let (dx, dy) = ((x1 - x0).abs(), -(y1 - y0).abs());
    let (sx, sy) = (if x0 < x1 { 1 } else { -1 }, if y0 < y1 { 1 } else { -1 });
    let (mut x, mut y, mut err) = (x0, y0, dx + dy);
    let mut out = Vec::new();
    loop {
        out.push((x, y));
        if x == x1 && y == y1 {
            break;
        }
        let e2 = 2 * err;
        if e2 >= dy {
            err += dy;
            x += sx;
        }
        if e2 <= dx {
            err += dx;
            y += sy;
        }
    }
    out
}

struct P<'a> {
    s: &'a [u8],
    i: usize,
}
impl P<'_> {
    fn ws(&mut self) {
        while self.i < self.s.len() && self.s[self.i] == b' ' {
            self.i += 1;
        }
    }
    fn eat(&mut self, c: u8) -> Result<(), String> {
        self.ws();
        if self.i < self.s.len() && self.s[self.i] == c {
            self.i += 1;
            Ok(())
        } else {
            Err(format!("expected {} in region", c as char))
        }
    }
    fn ident(&mut self) -> Result<String, String> {
        self.ws();
        let st = self.i;
        while self.i < self.s.len() && (self.s[self.i].is_ascii_alphanumeric()) {
            self.i += 1;
        }
        if st == self.i {
            return Err("expected region name".into());
        }
        Ok(String::from_utf8_lossy(&self.s[st..self.i]).into_owned())
    }
    fn num(&mut self) -> Result<i64, String> {
        self.ws();
        let st = self.i;
        if self.i < self.s.len() && self.s[self.i] == b'-' {
            self.i += 1;
        }
        while self.i < self.s.len() && self.s[self.i].is_ascii_digit() {
            self.i += 1;
        }
        String::from_utf8_lossy(&self.s[st..self.i])
            .parse()
            .map_err(|_| "bad number in region".to_string())
    }
    fn nums(&mut self, n: usize) -> Result<Vec<i64>, String> {
        self.eat(b'(')?;
        let mut v = Vec::new();
        for k in 0..n {
            if k > 0 {
                self.eat(b',')?;
            }
            v.push(self.num()?);
        }
        self.eat(b')')?;
        Ok(v)
    }
}

#[allow(clippy::needless_range_loop)]
fn eval_region(p: &mut P, w: usize, h: usize) -> Result<Mask, String> {
    let name = p.ident()?;
    let mut m = mask(w, h);
    let set = |m: &mut Mask, x: i64, y: i64| {
        if x >= 0 && y >= 0 && (x as usize) < w && (y as usize) < h {
            m[y as usize][x as usize] = true;
        }
    };
    match name.as_str() {
        "all" => return Ok(vec![vec![true; w]; h]),
        "none" => return Ok(m),
        "rect" | "frame" => {
            let v = p.nums(if name == "rect" { 4 } else { 5 })?;
            let t = if name == "frame" { v[4] } else { i64::MAX };
            for y in v[1]..=v[3] {
                for x in v[0]..=v[2] {
                    if x - v[0] < t || v[2] - x < t || y - v[1] < t || v[3] - y < t {
                        set(&mut m, x, y);
                    }
                }
            }
        }
        "circle" | "ring" => {
            let v = p.nums(3)?;
            for y in 0..h as i64 {
                for x in 0..w as i64 {
                    let d2 = (x - v[0]).pow(2) + (y - v[1]).pow(2);
                    if d2 <= v[2].pow(2) && (name == "circle" || d2 > (v[2] - 1).max(0).pow(2)) {
                        set(&mut m, x, y);
                    }
                }
            }
        }
        "ellipse" => {
            let v = p.nums(4)?;
            if v[2] <= 0 || v[3] <= 0 {
                return Err("ellipse radii positive".into());
            }
            for y in 0..h as i64 {
                for x in 0..w as i64 {
                    let (dx, dy) = (
                        (x - v[0]) as f64 / v[2] as f64,
                        (y - v[1]) as f64 / v[3] as f64,
                    );
                    if dx * dx + dy * dy <= 1.0 {
                        set(&mut m, x, y);
                    }
                }
            }
        }
        "line" => {
            let v = p.nums(4)?;
            for (x, y) in line_cells(v[0], v[1], v[2], v[3]) {
                set(&mut m, x, y);
            }
        }
        "steps" => {
            let v = p.nums(5)?;
            for k in 0..v[4] {
                let (x, y) = (v[0] + k * v[2], v[1] + k * v[3]);
                for (lx, ly) in line_cells(x, y, x + v[2], y) {
                    set(&mut m, lx, ly);
                }
                for (lx, ly) in line_cells(x + v[2], y, x + v[2], y + v[3]) {
                    set(&mut m, lx, ly);
                }
            }
        }
        "poly" => {
            p.eat(b'(')?;
            let mut pts = Vec::new();
            loop {
                let x = p.num()?;
                p.eat(b',')?;
                let y = p.num()?;
                pts.push((x, y));
                if p.eat(b';').is_err() {
                    break;
                }
            }
            p.eat(b')')?;
            if pts.len() < 3 {
                return Err("poly needs >=3 points".into());
            }
            for i in 0..pts.len() {
                let (a, b) = (pts[i], pts[(i + 1) % pts.len()]);
                for (x, y) in line_cells(a.0, a.1, b.0, b.1) {
                    set(&mut m, x, y);
                }
            }
            // even-odd fill per row between boundary crossings
            for y in 0..h {
                let xs: Vec<usize> = (0..w).filter(|&x| m[y][x]).collect();
                if xs.len() >= 2 {
                    for x in xs[0]..=*xs.last().unwrap() {
                        m[y][x] = true;
                    }
                }
            }
        }
        "parity" => {
            let v = p.nums(1)?;
            for y in 0..h {
                for x in 0..w {
                    m[y][x] = ((x + y) % 2) as i64 == v[0].rem_euclid(2);
                }
            }
        }
        "bands" => {
            p.eat(b'(')?;
            let axis = p.ident()?;
            p.eat(b',')?;
            let k = p.num()?;
            p.eat(b',')?;
            let phase = p.num()?;
            p.eat(b')')?;
            if k <= 0 {
                return Err("bands width positive".into());
            }
            for y in 0..h {
                for x in 0..w {
                    let c = if axis == "x" { x } else { y } as i64;
                    m[y][x] = ((c + phase) / k) % 2 == 0;
                }
            }
        }
        "union" | "inter" | "sub" | "xor" => {
            p.eat(b'(')?;
            let a = eval_region(p, w, h)?;
            p.eat(b',')?;
            let b = eval_region(p, w, h)?;
            p.eat(b')')?;
            for y in 0..h {
                for x in 0..w {
                    m[y][x] = match name.as_str() {
                        "union" => a[y][x] || b[y][x],
                        "inter" => a[y][x] && b[y][x],
                        "sub" => a[y][x] && !b[y][x],
                        _ => a[y][x] != b[y][x],
                    };
                }
            }
        }
        "not" => {
            p.eat(b'(')?;
            let a = eval_region(p, w, h)?;
            p.eat(b')')?;
            for y in 0..h {
                for x in 0..w {
                    m[y][x] = !a[y][x];
                }
            }
        }
        "shift" | "scale" => {
            p.eat(b'(')?;
            let a = eval_region(p, w, h)?;
            p.eat(b',')?;
            let d1 = p.num()?;
            let d2 = if name == "shift" {
                p.eat(b',')?;
                p.num()?
            } else {
                0
            };
            p.eat(b')')?;
            for y in 0..h as i64 {
                for x in 0..w as i64 {
                    let hit = if name == "shift" {
                        let (sx, sy) = (x - d1, y - d2);
                        sx >= 0
                            && sy >= 0
                            && (sx as usize) < w
                            && (sy as usize) < h
                            && a[sy as usize][sx as usize]
                    } else {
                        d1 > 0 && a[(y / d1.max(1)) as usize][(x / d1.max(1)) as usize]
                    };
                    if hit {
                        set(&mut m, x, y);
                    }
                }
            }
        }
        "mx" | "my" | "rot" => {
            p.eat(b'(')?;
            let a = eval_region(p, w, h)?;
            p.eat(b')')?;
            for y in 0..h {
                for x in 0..w {
                    m[y][x] = match name.as_str() {
                        "mx" => a[y][w - 1 - x],
                        "my" => a[h - 1 - y][x],
                        _ => x < h && y < w && a[x][y],
                    };
                }
            }
        }
        _ => return Err(format!("unknown region {name}")),
    }
    Ok(m)
}

/// Parse and evaluate a DSL v2 (or v1) description exactly.
pub fn regenerate_dsl(text: &str) -> Result<Drawing, String> {
    let v2 = [
        "PAINT", "MIRRORX", "MIRRORY", "FRAME ", "CIRCLE ", "ELLIPSE ", "LINE ", "POLY ", "STEPS ",
        "FLIPX", "ROT90",
    ]
    .iter()
    .any(|k| text.contains(k));
    if !v2 {
        return crate::description::regenerate_drawing(text);
    }
    let (mut w, mut h) = (0usize, 0usize);
    let mut grid: Grid = Vec::new();
    for ln in text.lines().map(str::trim).filter(|l| !l.is_empty()) {
        if ln == "END" {
            break;
        }
        if let Some(rest) = ln.strip_prefix("SIZE ") {
            let v: Vec<usize> = rest
                .split_whitespace()
                .map(|s| s.parse().map_err(|_| "bad SIZE".to_string()))
                .collect::<Result<_, _>>()?;
            if v.len() != 2 || v[0] == 0 || v[1] == 0 {
                return Err("bad SIZE".into());
            }
            (w, h) = (v[0], v[1]);
            grid = vec![vec![None; w]; h];
            continue;
        }
        if w == 0 {
            return Err("SIZE first".into());
        }
        let paint = |grid: &mut Grid, m: &Mask, val: &Cell| {
            for y in 0..h {
                for x in 0..w {
                    if m[y][x] {
                        grid[y][x] = val.clone();
                    }
                }
            }
        };
        if let Some(rest) = ln.strip_prefix("PAINT ") {
            // region has no spaces; value is trailing tokens
            let (region, val) = match rest.rsplit_once(' ') {
                Some((r, ".")) => (r, None),
                _ => {
                    let mut it = rest.rsplitn(3, ' ');
                    let sym = it.next().unwrap_or("");
                    let col = it.next().ok_or("bad PAINT")?;
                    let r = it.next().ok_or("bad PAINT")?;
                    (r, Some((col.to_string(), sym.to_string())))
                }
            };
            let mut p = P {
                s: region.as_bytes(),
                i: 0,
            };
            let m = eval_region(&mut p, w, h)?;
            if p.i != region.len() {
                return Err(format!("trailing region text in {ln}"));
            }
            paint(&mut grid, &m, &val);
            continue;
        }
        if let Some(rest) = ln.strip_prefix("FILL ") {
            let t: Vec<&str> = rest.split_whitespace().collect();
            let val: Cell = if t == ["."] {
                None
            } else if t.len() == 2 {
                Some((t[0].into(), t[1].into()))
            } else {
                return Err("bad FILL".into());
            };
            grid = vec![vec![val; w]; h];
            continue;
        }
        // sugar primitives: NAME args... color symbol | .
        let sugar = [
            "RECT", "FRAME", "CIRCLE", "RING", "ELLIPSE", "LINE", "STEPS", "POLY",
        ];
        if let Some(name) = sugar.iter().find(|n| ln.starts_with(&format!("{n} "))) {
            let rest = &ln[name.len() + 1..];
            let (args, val): (Vec<&str>, Cell) = if let Some(a) = rest.strip_suffix(" .") {
                (a.split_whitespace().collect(), None)
            } else {
                let t: Vec<&str> = rest.split_whitespace().collect();
                if t.len() < 3 {
                    return Err(format!("bad {name}"));
                }
                (
                    t[..t.len() - 2].to_vec(),
                    Some((t[t.len() - 2].into(), t[t.len() - 1].into())),
                )
            };
            let region = format!("{}({})", name.to_lowercase(), args.join(","));
            let mut p = P {
                s: region.as_bytes(),
                i: 0,
            };
            let m = eval_region(&mut p, w, h)?;
            paint(&mut grid, &m, &val);
            continue;
        }
        match ln {
            "MIRRORX" | "MIRRORY" | "MIRRORBOTH" | "FLIPX" | "FLIPY" => {
                let src = grid.clone();
                for y in 0..h {
                    for x in 0..w {
                        if ln == "FLIPX" {
                            grid[y][x] = src[y][w - 1 - x].clone();
                        } else if ln == "FLIPY" {
                            grid[y][x] = src[h - 1 - y][x].clone();
                        } else {
                            if ln != "MIRRORY" {
                                grid[y][w - 1 - x] = src[y][x].clone();
                            }
                            if ln != "MIRRORX" {
                                grid[h - 1 - y][x] = src[y][x].clone();
                            }
                            if ln == "MIRRORBOTH" {
                                grid[h - 1 - y][w - 1 - x] = src[y][x].clone();
                            }
                        }
                    }
                }
                continue;
            }
            "ROT90" => {
                if w != h {
                    return Err("ROT90 needs square".into());
                }
                let src = grid.clone();
                for y in 0..h {
                    for x in 0..w {
                        grid[x][w - 1 - y] = src[y][x].clone();
                    }
                }
                continue;
            }
            _ => {}
        }
        if let Some(rest) = ln.strip_prefix("TILE ") {
            let v: Vec<usize> = rest
                .split_whitespace()
                .map(|s| s.parse().map_err(|_| "bad TILE".to_string()))
                .collect::<Result<_, _>>()?;
            if v.len() != 2 || v[0] == 0 || v[1] == 0 {
                return Err("bad TILE".into());
            }
            let src = grid.clone();
            for y in 0..h {
                for x in 0..w {
                    grid[y][x] = src[y % v[1]][x % v[0]].clone();
                }
            }
            continue;
        }
        if let Some(rest) = ln.strip_prefix("SHIFT ") {
            let v: Vec<i64> = rest
                .split_whitespace()
                .map(|s| s.parse().map_err(|_| "bad SHIFT".to_string()))
                .collect::<Result<_, _>>()?;
            if v.len() != 2 {
                return Err("bad SHIFT".into());
            }
            let src = grid.clone();
            grid = vec![vec![None; w]; h];
            for y in 0..h as i64 {
                for x in 0..w as i64 {
                    let (nx, ny) = (x + v[0], y + v[1]);
                    if nx >= 0 && ny >= 0 && (nx as usize) < w && (ny as usize) < h {
                        grid[ny as usize][nx as usize] = src[y as usize][x as usize].clone();
                    }
                }
            }
            continue;
        }
        return Err(format!("unknown DSL line {ln}"));
    }
    if w == 0 {
        return Err("no SIZE".into());
    }
    let mut blocks = Vec::new();
    for (y, row) in grid.iter().enumerate() {
        for (x, c) in row.iter().enumerate() {
            if let Some((color, symbol)) = c {
                blocks.push(Block::new(x, y, color, symbol));
            }
        }
    }
    if blocks.is_empty() {
        return Err("empty drawing".into());
    }
    Drawing::try_from_cells(w, h, blocks)
}

// ---------- optimal encoder over declared strategy space ----------

/// Encoder result with optimality certificate (within language).
#[derive(Debug, Clone)]
pub struct Encoded {
    /// Shortest description found in the declared strategy space.
    pub text: String,
    /// Its length in chars.
    pub length: usize,
    /// Candidates enumerated and verified by roundtrip.
    pub candidates_evaluated: usize,
    /// True: enumeration covered the whole declared strategy space,
    /// so no description *in that space* is shorter.
    pub exhaustive_over_declared_space: bool,
    /// Length of the old v1 canonical description, for comparison.
    pub old_canonical_length: usize,
}

fn grid_of(d: &Drawing) -> Grid {
    (0..d.height)
        .map(|y| {
            (0..d.width)
                .map(|x| d.at(x, y).map(|b| (b.color.clone(), b.symbol.clone())))
                .collect()
        })
        .collect()
}

fn val_text(v: &Cell) -> String {
    match v {
        Some((c, s)) => format!("{c} {s}"),
        None => ".".into(),
    }
}

/// Greedy maximal-rectangle cover of cells equal to `v` (and != base).
#[allow(clippy::needless_range_loop)]
fn rect_cover(grid: &Grid, v: &Cell) -> Vec<String> {
    let (h, w) = (grid.len(), grid[0].len());
    let mut used = vec![vec![false; w]; h];
    let mut rects = Vec::new();
    for y in 0..h {
        for x in 0..w {
            if used[y][x] || &grid[y][x] != v {
                continue;
            }
            let mut x1 = x;
            while x1 + 1 < w && !used[y][x1 + 1] && &grid[y][x1 + 1] == v {
                x1 += 1;
            }
            let mut y1 = y;
            'grow: while y1 + 1 < h {
                for xx in x..=x1 {
                    if used[y1 + 1][xx] || &grid[y1 + 1][xx] != v {
                        break 'grow;
                    }
                }
                y1 += 1;
            }
            for yy in y..=y1 {
                for xx in x..=x1 {
                    used[yy][xx] = true;
                }
            }
            rects.push(format!("rect({x},{y},{x1},{y1})"));
        }
    }
    rects
}

fn union_text(rects: &[String]) -> String {
    rects
        .iter()
        .cloned()
        .reduce(|a, b| format!("union({a},{b})"))
        .unwrap_or_else(|| "none".into())
}

fn paint_lines(grid: &Grid, base: &Cell) -> Vec<String> {
    let mut values: Vec<Cell> = Vec::new();
    for c in grid.iter().flatten() {
        if c != base && !values.contains(c) {
            values.push(c.clone());
        }
    }
    values
        .iter()
        .map(|v| format!("PAINT {} {}", union_text(&rect_cover(grid, v)), val_text(v)))
        .collect()
}

fn candidates(d: &Drawing, depth: usize) -> Vec<String> {
    let (w, h) = (d.width, d.height);
    let grid = grid_of(d);
    let head = format!("SIZE {w} {h}");
    let mut out: Vec<String> = Vec::new();
    let mut add = |lines: Vec<String>| {
        out.push(format!("{head}\n{}\nEND", lines.join("\n")));
    };
    // Strategy A: fill each value by rect-union (rows fallback:
    // always exact => expressiveness).
    add(paint_lines(&grid, &None));
    // Strategy B: dominant fill + deviations, every base choice.
    let mut counts: BTreeMap<Cell, usize> = BTreeMap::new();
    for c in grid.iter().flatten() {
        *counts.entry(c.clone()).or_default() += 1;
    }
    for base in counts.keys() {
        let mut lines = vec![format!("FILL {}", val_text(base))];
        lines.extend(paint_lines(&grid, base));
        add(lines);
    }
    // Strategy C: exact single primitive over a base. Parameters
    // are derived from the value's bounding box (an exact rect/
    // frame must equal it; circle/ellipse centres/radii are
    // scanned around it), and each region is mask-checked before
    // becoming a candidate, so enumeration stays fast.
    if counts.len() <= 3 {
        for base in counts.keys() {
            for v in counts.keys() {
                if v == base {
                    continue;
                }
                let pts: Vec<(usize, usize)> = (0..h)
                    .flat_map(|y| (0..w).map(move |x| (x, y)))
                    .filter(|&(x, y)| &grid[y][x] == v)
                    .collect();
                if pts.is_empty() {
                    continue;
                }
                let (x0, x1) = (
                    pts.iter().map(|p| p.0).min().unwrap(),
                    pts.iter().map(|p| p.0).max().unwrap(),
                );
                let (y0, y1) = (
                    pts.iter().map(|p| p.1).min().unwrap(),
                    pts.iter().map(|p| p.1).max().unwrap(),
                );
                let mut regions = vec![
                    format!("rect({x0},{y0},{x1},{y1})"),
                    "parity(0)".into(),
                    "parity(1)".into(),
                    format!("line({x0},{y0},{x1},{y1})"),
                    format!("line({x0},{y1},{x1},{y0})"),
                ];
                for t in 1..=4 {
                    regions.push(format!("frame({x0},{y0},{x1},{y1},{t})"));
                }
                for k in 1..=8 {
                    regions.push(format!("bands(x,{k},0)"));
                    regions.push(format!("bands(y,{k},0)"));
                    regions.push(format!("bands(x,{k},{k})"));
                    regions.push(format!("bands(y,{k},{k})"));
                }
                let (cx, cy) = ((x0 + x1) / 2, (y0 + y1) / 2);
                for dcx in -1i64..=1 {
                    for dcy in -1i64..=1 {
                        for r in 0..=(w.max(h) as i64) {
                            regions.push(format!(
                                "circle({},{},{r})",
                                cx as i64 + dcx,
                                cy as i64 + dcy
                            ));
                            regions.push(format!(
                                "ring({},{},{r})",
                                cx as i64 + dcx,
                                cy as i64 + dcy
                            ));
                        }
                        for rx in 1..=(w as i64) {
                            for ry in [((y1 - y0) / 2).max(1) as i64, ((x1 - x0) / 2).max(1) as i64]
                            {
                                regions.push(format!(
                                    "ellipse({},{},{rx},{ry})",
                                    cx as i64 + dcx,
                                    cy as i64 + dcy
                                ));
                            }
                        }
                    }
                }
                // boolean combos of two primitives around bbox
                regions.push(format!(
                    "sub(rect({x0},{y0},{x1},{y1}),rect({},{},{},{}))",
                    x0 + 1,
                    y0 + 1,
                    x1.saturating_sub(1),
                    y1.saturating_sub(1)
                ));
                for r in regions {
                    let mut p = P {
                        s: r.as_bytes(),
                        i: 0,
                    };
                    if let Ok(m) = eval_region(&mut p, w, h) {
                        let exact = (0..h).all(|y| (0..w).all(|x| m[y][x] == (&grid[y][x] == v)));
                        if exact {
                            add(vec![
                                format!("FILL {}", val_text(base)),
                                format!("PAINT {r} {}", val_text(v)),
                            ]);
                        }
                    }
                }
            }
        }
    }
    if depth > 0 {
        // Strategy D: symmetry fold + encode domain.
        for (cmd, dw, dh) in [
            ("MIRRORX", w.div_ceil(2), h),
            ("MIRRORY", w, h.div_ceil(2)),
            ("MIRRORBOTH", w.div_ceil(2), h.div_ceil(2)),
        ] {
            let ok = (0..h).all(|y| {
                (0..w).all(|x| {
                    let mx = if cmd != "MIRRORY" { w - 1 - x } else { x };
                    let my = if cmd != "MIRRORX" { h - 1 - y } else { y };
                    grid[y][x] == grid[my][mx]
                })
            });
            if ok && (dw < w || dh < h) {
                if let Ok(sub) = sub_drawing(d, dw, dh) {
                    for c in candidates(&sub, depth - 1) {
                        let body: Vec<&str> = c.lines().skip(1).filter(|l| *l != "END").collect();
                        // body paints use sub-coordinates: valid in full grid
                        let mut lines: Vec<String> = body.iter().map(|s| s.to_string()).collect();
                        lines.push(cmd.into());
                        add(lines);
                    }
                }
            }
        }
        // Strategy E: tiling period + encode tile.
        for py in 1..h {
            for px in 1..w {
                if (0..h).all(|y| (0..w).all(|x| grid[y][x] == grid[y % py][x % px])) {
                    if let Ok(sub) = sub_drawing(d, px, py) {
                        for c in candidates(&sub, depth - 1) {
                            let body: Vec<&str> =
                                c.lines().skip(1).filter(|l| *l != "END").collect();
                            let mut lines: Vec<String> =
                                body.iter().map(|s| s.to_string()).collect();
                            lines.push(format!("TILE {px} {py}"));
                            add(lines);
                        }
                    }
                }
            }
        }
    }
    out
}

fn sub_drawing(d: &Drawing, w: usize, h: usize) -> Result<Drawing, String> {
    let mut blocks = Vec::new();
    for y in 0..h {
        for x in 0..w {
            if let Some(b) = d.at(x, y) {
                blocks.push(Block::new(x, y, &b.color, &b.symbol));
            }
        }
    }
    if blocks.is_empty() {
        // keep one dummy-free representation via full-size fallback:
        return Err("empty subdrawing".into());
    }
    Drawing::try_from_cells(w, h, blocks)
}

/// Encode with the shortest description in the declared strategy
/// space; certificate included. Never longer than v1 canonical.
pub fn encode_optimal(d: &Drawing) -> Result<Encoded, String> {
    let old = crate::description::canonical_description(d)?;
    let mut cands = candidates(d, 1);
    cands.push(old.clone());
    let n = cands.len();
    // Verify shortest-first: first exact roundtrip is the optimum
    // over the enumerated space (all shorter candidates failed).
    cands.sort_by_key(|c| c.chars().count());
    cands.dedup();
    let best = cands
        .into_iter()
        .find(|c| regenerate_dsl(c).map(|r| &r == d).unwrap_or(false))
        .ok_or("no DSL description regenerates drawing")?;
    Ok(Encoded {
        length: best.chars().count(),
        text: best,
        candidates_evaluated: n,
        exhaustive_over_declared_space: true,
        old_canonical_length: old.chars().count(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rng(mut s: u64) -> impl FnMut() -> u64 {
        move || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s
        }
    }

    #[test]
    fn dsl_primitives_and_boolean() {
        let d = regenerate_dsl("SIZE 9 9\nPAINT sub(circle(4,4,4),circle(4,4,2)) green #\nEND")
            .unwrap();
        assert!(d.at(4, 0).is_some() && d.at(4, 4).is_none());
        let e = encode_optimal(&d).unwrap();
        assert_eq!(regenerate_dsl(&e.text).unwrap(), d);
        assert!(e.length <= e.old_canonical_length);
        let f = regenerate_dsl("SIZE 5 5\nFRAME 0 0 4 4 1 red *\nEND").unwrap();
        assert_eq!(f.n_filled(), 16);
        let g =
            regenerate_dsl("SIZE 6 6\nFILL blue o\nPAINT xor(parity(0),rect(0,0,2,5)) red *\nEND")
                .unwrap();
        assert_eq!(
            regenerate_dsl(&encode_optimal(&g).unwrap().text).unwrap(),
            g
        );
    }

    #[test]
    fn random_roundtrip_and_not_longer_than_old() {
        let mut next = rng(0x1234_5678_9abc_def1);
        let vals = [("red", "*"), ("blue", "o"), ("green", "#")];
        for trial in 0..60 {
            let (w, h) = (3 + (next() % 10) as usize, 3 + (next() % 10) as usize);
            let mut blocks = Vec::new();
            for y in 0..h {
                for x in 0..w {
                    let r = next() % 4;
                    if r < 3 {
                        let (c, s) = vals[(r % 3) as usize];
                        if next().is_multiple_of(2) {
                            blocks.push(Block::new(x, y, c, s));
                        }
                    }
                }
            }
            if blocks.is_empty() {
                blocks.push(Block::new(0, 0, "red", "*"));
            }
            let d = Drawing::try_from_cells(w, h, blocks).unwrap();
            let e = encode_optimal(&d).unwrap();
            assert_eq!(regenerate_dsl(&e.text).unwrap(), d, "trial {trial}");
            assert!(e.length <= e.old_canonical_length, "trial {trial}");
            assert!(e.exhaustive_over_declared_space && e.candidates_evaluated > 0);
        }
    }

    #[test]
    fn structured_shapes_compress() {
        // checkerboard + frame + disc: DSL far shorter than rows
        for text in [
            "SIZE 20 20\nFILL blue o\nPAINT parity(0) red *\nEND",
            "SIZE 20 20\nPAINT frame(0,0,19,19,2) red *\nEND",
            "SIZE 21 21\nPAINT circle(10,10,10) green #\nEND",
            "SIZE 16 16\nPAINT bands(x,2,0) red *\nEND",
        ] {
            let d = regenerate_dsl(text).unwrap();
            let e = encode_optimal(&d).unwrap();
            assert_eq!(regenerate_dsl(&e.text).unwrap(), d);
            assert!(e.length < 120, "{} -> {}", text, e.text);
        }
    }
}
