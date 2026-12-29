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
//! fallback.
//!
//! READ ruler v2 (2026-12-25 next33, red/blue cycle 2):
//! the READ scorer accepts exactly the taught grammar below
//! ([`gate_read_description`]: 12 heads, 21 regions, canonical
//! form/bounds, checked SIZE) and rejects everything else —
//! v1 ROW/COLORS/SYMBOLS/PARITY/MIRROR/RULE/SHAPE/MODE/UNIQUE,
//! sugar RECT/FRAME/CIRCLE/RING/ELLIPSE/LINE/STEPS/POLY,
//! TASK/SEED bookkeeping, and the untaught `none` region are
//! refused, never silently accepted or stripped
//! ([`regenerate_read`]). `regenerate_dsl` itself stays the
//! internal evaluator (v1/sugar still parse there for internal
//! round-trips); only the READ path is taught-only. MIRRORX/Y/
//! BOTH copy FILLED cells onto their reflections and never
//! overwrite with empty (what "reflect the drawing onto
//! itself" says; mirroring after a FILL copies the fill too).
//! The economy reference is a search reference
//! ([`encode_optimal`]: declared strategy space A-E plus
//! merged runs, near-fold+patch, region algebra and greedy
//! dictionary restarts, all verified, shortest wins) —
//! shortest over that declared space, NOT a proven absolute
//! minimum; a stronger future search can beat it and
//! economy2 = min(1.25, reference/model) plus the length
//! ratio will show it instead of capping it away at 1.0.
//! Gated READ count (diagnostic, headline=false until the
//! anti-cheat gate passes): correct AND economy2 >= tau(size)
//! AND length beats the declared dumb-transcription length
//! ([`read_dumb_transcription_len`]) by >1% AND (not pure
//! rect-transcription shape OR economy2 >= 0.99), on the
//! discriminating-task denominator (tasks where the
//! reference beats that dumb length by >1%); raw counts
//! printed beside it. The length margin is semantic: the
//! shape check alone was evaded at zero cost by respelling
//! rect(...) as line(...) (BLUE D 2026-12-28). Old READ
//! economy scores are history, not comparable to ruler v2.

use engine_core::blocks::{Block, Drawing};
use std::collections::BTreeMap;

type Cell = Option<(String, String)>;
type Grid = Vec<Vec<Cell>>;
type Mask = Vec<Vec<bool>>;

/// Rules taught to the model before a READ task (DSL v2).
pub const DSL_V2_RULES: &str = "Description language (the engine understands exactly this and nothing else; learn it, then give the SHORTEST description in this language that regenerates exactly this drawing):\nSIZE w h\nPAINT region color symbol   -- paint a region; PAINT region . erases\nFILL color symbol | FILL .  -- whole grid\nregion: all, rect(x0,y0,x1,y1), frame(x0,y0,x1,y1,t) border,\n circle(cx,cy,r), ring(cx,cy,r), ellipse(cx,cy,rx,ry),\n line(x0,y0,x1,y1), steps(x0,y0,dx,dy,n) staircase,\n poly(x,y;x,y;...) filled polygon, parity(0|1) checkerboard,\n bands(x,k,phase) or bands(y,k,phase) stripes,\n union(a,b) inter(a,b) sub(a,b) xor(a,b) not(a),\n shift(a,dx,dy) mx(a) my(a) rot(a) scale(a,k) transforms\nMIRRORX | MIRRORY | MIRRORBOTH -- copy filled cells onto their reflections (empty cells never overwrite; mirroring after a FILL copies the fill too)\nTILE px py -- repeat top-left tile; SHIFT dx dy; FLIPX FLIPY ROT90\nEND\nCoordinates are 0-based, x right, y down. Lines apply in order.\nExact form (the scorer rejects anything else): SIZE first exactly once, END last exactly once; exactly single spaces inside a line, no tabs or other whitespace, no spaces inside a region; canonical decimal integers only (no +, no leading zeros, no -0); coordinates inside the grid and rect/frame corners in order; frame thickness t, circle/ring radius, ellipse radii, scale factor and bands k between 1 and max(w,h) (circle radius may be 0); bands phase in [0, 2k); shift and SHIFT offsets with |dx| < w and |dy| < h; steps count n in [1, 2*max(w,h)] and |dx| <= w, |dy| <= h; poly at least 3 points inside the grid; TILE px in [1,w], py in [1,h]; ROT90 only on a square grid; colour is lowercase letters, symbol is exactly one character other than '.'; region nesting at most 64 deep. Declared equivalences only: blank lines are ignored, CRLF line endings, and leading/trailing spaces on a line never change correctness (form defect only).\nExamples: a red frame: SIZE 5 5 / PAINT frame(0,0,4,4,1) red * / END.\nA checkerboard: SIZE 4 4 / FILL blue o / PAINT parity(0) red * / END.\nA disc with a hole: PAINT sub(circle(4,4,4),circle(4,4,2)) green #.\nAny correct description in this language is accepted; correctness is exact regeneration. Economy (reported separately, ruler v2): economy = min(1.25, reference_length / your_length) if correct, else 0, where the reference is the shortest description the engine's declared search finds in this language (not a proven absolute minimum). The gated READ count additionally requires economy >= tau(size) with tau = 0.85 if max(w,h) <= 5, 0.80 if max(w,h) <= 8, else 0.75, your length more than 1% shorter than the shortest declared dumb-transcription length (fill+deviation, merged runs, scanline and largest-area rect cover, complement spelling, single-union and per-run line and per-cell circle transcriptions over every base choice, TILE/MIRROR near-fold and all-period TILE/MIRROR plus deviation patch, subset region-dictionary set cover, region-algebra approximation plus patch, and greedy region-dictionary search with 32 restarts, all but near-fold within the declared w*h <= 900 compute budget; only spellings that regenerate exactly count), and a pure rect-transcription description (only FILL and PAINT of rect/union-of-rects) counts only at economy >= 0.99; gated counts use the discriminating-task denominator (tasks where the reference itself beats that dumb-transcription length by more than 1%), raw counts beside them. READ is diagnostic (headline=false) until the anti-cheat gate passes.";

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

/// Coordinate magnitude cap for region primitives: valid
/// coordinates sit in/near the grid; `rect(-10^8,0,10^8,1)`,
/// `line(0,0,10^8,0)` and `steps(...,10^8)` previously looped
/// (or OOM-killed) instead of erroring cleanly.
const MAX_COORD: i64 = 1_000_000;
/// Region nesting cap: 100k nested `not(` overflowed the stack.
const MAX_REGION_DEPTH: usize = 64;

fn check_coord(v: i64) -> Result<(), String> {
    // `unsigned_abs`: `i64::MIN.abs()` overflowed (panic in
    // debug, wrapped negative and passed the cap in release),
    // so the most extreme coordinate was the one accepted.
    if v.unsigned_abs() > MAX_COORD as u64 {
        return Err(format!("region coordinate {v} out of range"));
    }
    Ok(())
}

#[allow(clippy::needless_range_loop)]
fn eval_region(p: &mut P, w: usize, h: usize) -> Result<Mask, String> {
    eval_region_depth(p, w, h, 0)
}

#[allow(clippy::needless_range_loop)]
fn eval_region_depth(p: &mut P, w: usize, h: usize, depth: usize) -> Result<Mask, String> {
    if depth > MAX_REGION_DEPTH {
        return Err("region nesting too deep".into());
    }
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
            for &c in &v[..4] {
                check_coord(c)?;
            }
            if v[2] < v[0] || v[3] < v[1] {
                return Err(format!("{name} corners out of order"));
            }
            let t = if name == "frame" {
                if v[4] < 1 {
                    return Err("frame thickness must be positive".into());
                }
                v[4]
            } else {
                i64::MAX
            };
            // Iterate only the grid intersection, never the raw
            // (possibly huge) coordinate range.
            for y in v[1].max(0)..=v[3].min(h as i64 - 1) {
                for x in v[0].max(0)..=v[2].min(w as i64 - 1) {
                    if x - v[0] < t || v[2] - x < t || y - v[1] < t || v[3] - y < t {
                        set(&mut m, x, y);
                    }
                }
            }
        }
        "circle" | "ring" => {
            let v = p.nums(3)?;
            for &c in &v {
                check_coord(c)?;
            }
            if v[2] < 0 || (name == "ring" && v[2] == 0) {
                return Err("circle radius must be non-negative, ring radius positive".into());
            }
            for y in 0..h as i64 {
                for x in 0..w as i64 {
                    // i128: a huge radius overflowed i64 squaring.
                    let d2 = (x as i128 - v[0] as i128).pow(2) + (y as i128 - v[1] as i128).pow(2);
                    let r2 = (v[2] as i128).pow(2);
                    let inner = ((v[2] - 1).max(0) as i128).pow(2);
                    if d2 <= r2 && (name == "circle" || d2 > inner) {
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
            for &c in &v {
                check_coord(c)?;
            }
            for y in 0..h as i64 {
                for x in 0..w as i64 {
                    let (dx, dy) = (
                        (x as i128 - v[0] as i128) as f64 / v[2] as f64,
                        (y as i128 - v[1] as i128) as f64 / v[3] as f64,
                    );
                    if dx * dx + dy * dy <= 1.0 {
                        set(&mut m, x, y);
                    }
                }
            }
        }
        "line" => {
            let v = p.nums(4)?;
            for &c in &v {
                check_coord(c)?;
            }
            for (x, y) in line_cells(v[0], v[1], v[2], v[3]) {
                set(&mut m, x, y);
            }
        }
        "steps" => {
            let v = p.nums(5)?;
            for &c in &v {
                check_coord(c)?;
            }
            if v[4] < 1
                || (v[4] as i128) * (v[2].unsigned_abs() as i128 + v[3].unsigned_abs() as i128 + 1)
                    > 4_000_000
            {
                return Err("steps count/work out of range".into());
            }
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
            for &(px, py) in &pts {
                check_coord(px)?;
                check_coord(py)?;
            }
            // Work cap like steps: many far-apart points each
            // rasterised a ~2,000,000-cell edge, unbounded in
            // total.
            let edge_work: i128 = (0..pts.len())
                .map(|i| {
                    let (a, b) = (pts[i], pts[(i + 1) % pts.len()]);
                    (b.0 as i128 - a.0 as i128).abs() + (b.1 as i128 - a.1 as i128).abs() + 1
                })
                .sum();
            if edge_work > 4_000_000 {
                return Err("poly edge work out of range".into());
            }
            for i in 0..pts.len() {
                let (a, b) = (pts[i], pts[(i + 1) % pts.len()]);
                for (x, y) in line_cells(a.0, a.1, b.0, b.1) {
                    set(&mut m, x, y);
                }
            }
            // Even-odd interior fill. Filling min..max boundary
            // per row (the previous code) filled the notch of a
            // concave polygon too: poly(0,0;4,0;4,4;2,2;0,4)
            // painted the whole 5x5 square.
            for y in 0..h as i64 {
                for x in 0..w as i64 {
                    if m[y as usize][x as usize] {
                        continue;
                    }
                    let mut inside = false;
                    for i in 0..pts.len() {
                        let (x0, y0) = pts[i];
                        let (x1, y1) = pts[(i + 1) % pts.len()];
                        if (y0 > y) != (y1 > y) {
                            // Crossing x-coordinate as a fraction;
                            // compare without floating point.
                            let num = (x1 as i128 - x0 as i128) * (y as i128 - y0 as i128);
                            let den = y1 as i128 - y0 as i128;
                            let lhs = (x as i128 - x0 as i128) * den;
                            if (den > 0 && lhs < num) || (den < 0 && lhs > num) {
                                inside = !inside;
                            }
                        }
                    }
                    if inside {
                        set(&mut m, x, y);
                    }
                }
            }
        }
        "parity" => {
            let v = p.nums(1)?;
            if v[0] != 0 && v[0] != 1 {
                return Err("parity takes 0 or 1".into());
            }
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
            if axis != "x" && axis != "y" {
                return Err("bands axis must be x or y".into());
            }
            for y in 0..h {
                for x in 0..w {
                    let c = if axis == "x" { x } else { y } as i128;
                    // Euclidean division: truncating division
                    // made a negative phase produce a distorted
                    // pattern (bands(x,2,-1) painted ***..*
                    // instead of stripes).
                    m[y][x] = (c + phase as i128).div_euclid(k as i128).rem_euclid(2) == 0;
                }
            }
        }
        "union" | "inter" | "sub" | "xor" => {
            p.eat(b'(')?;
            let a = eval_region_depth(p, w, h, depth + 1)?;
            p.eat(b',')?;
            let b = eval_region_depth(p, w, h, depth + 1)?;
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
            let a = eval_region_depth(p, w, h, depth + 1)?;
            p.eat(b')')?;
            for y in 0..h {
                for x in 0..w {
                    m[y][x] = !a[y][x];
                }
            }
        }
        "shift" | "scale" => {
            p.eat(b'(')?;
            let a = eval_region_depth(p, w, h, depth + 1)?;
            p.eat(b',')?;
            let d1 = p.num()?;
            let d2 = if name == "shift" {
                p.eat(b',')?;
                p.num()?
            } else {
                0
            };
            p.eat(b')')?;
            if name == "scale" && d1 < 1 {
                return Err("scale factor must be positive".into());
            }
            for y in 0..h as i64 {
                for x in 0..w as i64 {
                    let hit = if name == "shift" {
                        let (sx, sy) = (x as i128 - d1 as i128, y as i128 - d2 as i128);
                        sx >= 0
                            && sy >= 0
                            && sx < w as i128
                            && sy < h as i128
                            && a[sy as usize][sx as usize]
                    } else {
                        a[(y / d1) as usize][(x / d1) as usize]
                    };
                    if hit {
                        set(&mut m, x, y);
                    }
                }
            }
        }
        "mx" | "my" | "rot" => {
            p.eat(b'(')?;
            let a = eval_region_depth(p, w, h, depth + 1)?;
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
    // Line-based detection. Substring detection missed taught
    // DSL whose only v2 lines were SHIFT/FLIPY/MIRRORBOTH/RING/
    // RECT sugar (rejected as unknown v1 lines), and a v1
    // answer whose symbol was literally PAINT/FLIPX was routed
    // to the v2 parser and rejected there.
    let v2 = text.lines().map(str::trim).any(|ln| {
        let head = ln.split_whitespace().next().unwrap_or("");
        matches!(
            head,
            "PAINT"
                | "FILL"
                | "TILE"
                | "MIRRORX"
                | "MIRRORY"
                | "MIRRORBOTH"
                | "FLIPX"
                | "FLIPY"
                | "ROT90"
                | "SHIFT"
                | "FRAME"
                | "CIRCLE"
                | "RING"
                | "ELLIPSE"
                | "LINE"
                | "POLY"
                | "STEPS"
        ) || (head == "RECT" && ln.split_whitespace().count() >= 6)
    });
    if !v2 {
        return crate::description::regenerate_drawing(text);
    }
    let (mut w, mut h) = (0usize, 0usize);
    let mut grid: Grid = Vec::new();
    // END must be the last line: junk after END was silently
    // ignored and the answer still scored correct; a missing
    // END was accepted too. Both are outside the taught grammar.
    let mut lines: Vec<&str> = text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    if lines.last() == Some(&"END") {
        lines.pop();
    } else {
        return Err("description must end with an END line".into());
    }
    for ln in lines {
        if let Some(rest) = ln.strip_prefix("SIZE ") {
            let v: Vec<usize> = rest
                .split_whitespace()
                .map(|s| s.parse().map_err(|_| "bad SIZE".to_string()))
                .collect::<Result<_, _>>()?;
            if v.len() != 2 {
                return Err("bad SIZE".into());
            }
            if w != 0 {
                return Err("duplicate SIZE line".into());
            }
            crate::description::check_grid_size(v[0], v[1])?;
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
            if let Some((color, symbol)) = &val {
                crate::description::check_cell_tokens(color, symbol)?;
            }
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
                crate::description::check_cell_tokens(t[0], t[1])?;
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
            if let Some((color, symbol)) = &val {
                crate::description::check_cell_tokens(color, symbol)?;
            }
            // POLY points may be space-separated ("POLY 0,0 2,0
            // 0,2 red *") as well as the region form's
            // semicolons; joining with commas made the sugar
            // form unusable.
            let region = if *name == "POLY" {
                format!("poly({})", args.join(";"))
            } else {
                format!("{}({})", name.to_lowercase(), args.join(","))
            };
            let mut p = P {
                s: region.as_bytes(),
                i: 0,
            };
            let m = eval_region(&mut p, w, h)?;
            if p.i != region.len() {
                // "RECT 0 0 1 0) red *" previously painted and
                // scored, the stray ")" never checked.
                return Err(format!("trailing sugar text in {ln}"));
            }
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
                        } else if src[y][x].is_some() {
                            // Copy-filled semantics (READ ruler
                            // v2): mirror copies filled cells
                            // onto reflections, never overwrites
                            // with empty.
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
            if v.len() != 2 || v[0] == 0 || v[1] == 0 || v[0] > w || v[1] > h {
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
                    let (nx, ny) = (x as i128 + v[0] as i128, y as i128 + v[1] as i128);
                    if nx >= 0 && ny >= 0 && nx < w as i128 && ny < h as i128 {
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
                blocks.push(Block::try_new(x, y, color.clone(), symbol.clone())?);
            }
        }
    }
    if blocks.is_empty() {
        return Err("empty drawing".into());
    }
    Drawing::try_from_cells(w, h, blocks)
}

// ---------- READ taught-grammar gate (ruler v2) ----------

/// Line heads taught by [`DSL_V2_RULES`]. Anything else (v1
/// ROW/COLORS/SYMBOLS/PARITY/MIRROR/RULE/SHAPE/MODE/UNIQUE,
/// sugar RECT/FRAME/CIRCLE/RING/ELLIPSE/LINE/STEPS/POLY,
/// TASK/SEED bookkeeping) is rejected on the READ path.
pub const READ_TAUGHT_HEADS: [&str; 12] = [
    "SIZE",
    "PAINT",
    "FILL",
    "MIRRORX",
    "MIRRORY",
    "MIRRORBOTH",
    "TILE",
    "SHIFT",
    "FLIPX",
    "FLIPY",
    "ROT90",
    "END",
];

/// Region names taught by [`DSL_V2_RULES`] (21; `none` is not
/// taught and is rejected).
pub const READ_TAUGHT_REGIONS: [&str; 21] = [
    "all", "rect", "frame", "circle", "ring", "ellipse", "line", "steps", "poly", "parity",
    "bands", "union", "inter", "sub", "xor", "not", "shift", "mx", "my", "rot", "scale",
];

fn canon_int(s: &str) -> Option<i64> {
    if s.is_empty() {
        return None;
    }
    let digits = s.strip_prefix('-').unwrap_or(s);
    if digits.is_empty()
        || !digits.bytes().all(|b| b.is_ascii_digit())
        || (digits.len() > 1 && digits.starts_with('0'))
        || s == "-0"
    {
        return None;
    }
    s.parse::<i64>().ok()
}

struct RegionGate<'a> {
    s: &'a [u8],
    i: usize,
    w: i64,
    h: i64,
    nodes: usize,
}

impl RegionGate<'_> {
    fn eat(&mut self, c: u8) -> Result<(), String> {
        if self.i < self.s.len() && self.s[self.i] == c {
            self.i += 1;
            Ok(())
        } else {
            Err(format!("expected {} in region", c as char))
        }
    }
    fn ident(&mut self) -> Result<String, String> {
        let st = self.i;
        while self.i < self.s.len() && self.s[self.i].is_ascii_alphabetic() {
            self.i += 1;
        }
        if st == self.i {
            return Err("expected region name".into());
        }
        Ok(String::from_utf8_lossy(&self.s[st..self.i]).into_owned())
    }
    fn int(&mut self) -> Result<i64, String> {
        let st = self.i;
        if self.i < self.s.len() && self.s[self.i] == b'-' {
            self.i += 1;
        }
        while self.i < self.s.len() && self.s[self.i].is_ascii_digit() {
            self.i += 1;
        }
        let tok = std::str::from_utf8(&self.s[st..self.i]).map_err(|_| "bad int")?;
        canon_int(tok).ok_or_else(|| format!("non-canonical integer {tok:?} in region"))
    }
    fn ints(&mut self, n: usize) -> Result<Vec<i64>, String> {
        self.eat(b'(')?;
        let mut v = Vec::new();
        for k in 0..n {
            if k > 0 {
                self.eat(b',')?;
            }
            v.push(self.int()?);
        }
        self.eat(b')')?;
        Ok(v)
    }
    fn in_x(&self, x: i64) -> Result<(), String> {
        if (0..self.w).contains(&x) {
            Ok(())
        } else {
            Err(format!("x {x} outside grid"))
        }
    }
    fn in_y(&self, y: i64) -> Result<(), String> {
        if (0..self.h).contains(&y) {
            Ok(())
        } else {
            Err(format!("y {y} outside grid"))
        }
    }
    fn region(&mut self, depth: usize) -> Result<(), String> {
        if depth > 64 {
            return Err("region nesting > 64".into());
        }
        self.nodes += 1;
        if self.nodes > 10_000 {
            return Err("region node cap".into());
        }
        let name = self.ident()?;
        if !READ_TAUGHT_REGIONS.contains(&name.as_str()) {
            return Err(format!("untaught region {name:?}"));
        }
        let maxd = self.w.max(self.h);
        match name.as_str() {
            "all" => Ok(()),
            "rect" | "frame" | "line" => {
                let v = self.ints(if name == "frame" { 5 } else { 4 })?;
                self.in_x(v[0])?;
                self.in_y(v[1])?;
                self.in_x(v[2])?;
                self.in_y(v[3])?;
                if name != "line" && (v[2] < v[0] || v[3] < v[1]) {
                    return Err("corners out of order".into());
                }
                if name == "frame" && !(1..=maxd).contains(&v[4]) {
                    return Err("frame thickness out of range".into());
                }
                Ok(())
            }
            "circle" | "ring" => {
                let v = self.ints(3)?;
                self.in_x(v[0])?;
                self.in_y(v[1])?;
                let lo = if name == "ring" { 1 } else { 0 };
                if !(lo..=maxd).contains(&v[2]) {
                    return Err("radius out of range".into());
                }
                Ok(())
            }
            "ellipse" => {
                let v = self.ints(4)?;
                self.in_x(v[0])?;
                self.in_y(v[1])?;
                if !(1..=maxd).contains(&v[2]) || !(1..=maxd).contains(&v[3]) {
                    return Err("ellipse radii out of range".into());
                }
                Ok(())
            }
            "steps" => {
                let v = self.ints(5)?;
                self.in_x(v[0])?;
                self.in_y(v[1])?;
                if v[2].abs() > self.w || v[3].abs() > self.h || !(1..=2 * maxd).contains(&v[4]) {
                    return Err("steps args out of range".into());
                }
                Ok(())
            }
            "poly" => {
                self.eat(b'(')?;
                let mut pts = 0usize;
                loop {
                    let x = self.int()?;
                    self.eat(b',')?;
                    let y = self.int()?;
                    self.in_x(x)?;
                    self.in_y(y)?;
                    pts += 1;
                    if pts > 4 * (self.w + self.h) as usize {
                        return Err("poly point cap".into());
                    }
                    if self.eat(b';').is_err() {
                        break;
                    }
                }
                self.eat(b')')?;
                if pts < 3 {
                    return Err("poly needs >=3 points".into());
                }
                Ok(())
            }
            "parity" => {
                let v = self.ints(1)?;
                if v[0] != 0 && v[0] != 1 {
                    return Err("parity takes 0 or 1".into());
                }
                Ok(())
            }
            "bands" => {
                self.eat(b'(')?;
                let axis = self.ident()?;
                if axis != "x" && axis != "y" {
                    return Err("bands axis must be x or y".into());
                }
                self.eat(b',')?;
                let k = self.int()?;
                self.eat(b',')?;
                let phase = self.int()?;
                self.eat(b')')?;
                if !(1..=maxd).contains(&k) || !(0..2 * k).contains(&phase) {
                    return Err("bands k/phase out of canonical range".into());
                }
                Ok(())
            }
            "union" | "inter" | "sub" | "xor" => {
                self.eat(b'(')?;
                self.region(depth + 1)?;
                self.eat(b',')?;
                self.region(depth + 1)?;
                self.eat(b')')
            }
            "not" | "mx" | "my" | "rot" => {
                self.eat(b'(')?;
                self.region(depth + 1)?;
                self.eat(b')')
            }
            "shift" => {
                self.eat(b'(')?;
                self.region(depth + 1)?;
                self.eat(b',')?;
                let dx = self.int()?;
                self.eat(b',')?;
                let dy = self.int()?;
                self.eat(b')')?;
                if dx.abs() >= self.w || dy.abs() >= self.h {
                    return Err("shift outside grid extent".into());
                }
                Ok(())
            }
            "scale" => {
                self.eat(b'(')?;
                self.region(depth + 1)?;
                self.eat(b',')?;
                let k = self.int()?;
                self.eat(b')')?;
                if !(1..=maxd).contains(&k) {
                    return Err("scale factor out of range".into());
                }
                Ok(())
            }
            _ => unreachable!(),
        }
    }
}

fn valid_read_color(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_lowercase())
}

fn valid_read_symbol(s: &str) -> bool {
    let mut ch = s.chars();
    matches!((ch.next(), ch.next()), (Some(c), None) if c != '.' && !c.is_whitespace())
}

/// Full taught-grammar gate for READ answers (ruler v2):
/// heads + regions + canonical form/bounds, checked SIZE
/// (checked_mul via `description::check_grid_size`, 1M-cell
/// cap — no wrap, no huge allocation). Declared equivalences
/// only: blank lines ignored, CRLF, leading/trailing spaces
/// on a line. Returns (w, h).
pub fn gate_read_description(text: &str) -> Result<(usize, usize), String> {
    if text.chars().count() > 1_000_000 {
        return Err("description length cap".into());
    }
    if text
        .chars()
        .any(|c| c.is_whitespace() && !matches!(c, ' ' | '\n' | '\r'))
    {
        return Err("tab/other whitespace not in taught form".into());
    }
    let mut lines: Vec<&str> = Vec::new();
    for raw in text.split('\n') {
        let ln = raw.strip_suffix('\r').unwrap_or(raw);
        if ln.contains('\r') {
            return Err("stray CR".into());
        }
        let t = ln.trim_matches(' ');
        if t.is_empty() {
            continue; // declared: blank lines ignored
        }
        if t.contains("  ") {
            return Err(format!("double space in {t:?}"));
        }
        lines.push(t);
    }
    if lines.len() < 2 || lines.len() > 10_000 {
        return Err("line count out of range".into());
    }
    if *lines.last().unwrap() != "END" {
        return Err("must end with END".into());
    }
    if lines.iter().filter(|l| **l == "END").count() != 1 {
        return Err("duplicate END".into());
    }
    let st: Vec<&str> = lines[0].split(' ').collect();
    if st.len() != 3 || st[0] != "SIZE" {
        return Err("first line must be SIZE w h".into());
    }
    let w = canon_int(st[1]).filter(|v| *v > 0).ok_or("bad SIZE w")? as usize;
    let h = canon_int(st[2]).filter(|v| *v > 0).ok_or("bad SIZE h")? as usize;
    crate::description::check_grid_size(w, h)?;
    for ln in &lines[1..lines.len() - 1] {
        let toks: Vec<&str> = ln.split(' ').collect();
        let head = toks[0];
        if !READ_TAUGHT_HEADS.contains(&head) || head == "SIZE" || head == "END" {
            return Err(format!("untaught/misplaced line head {head:?}"));
        }
        match head {
            "PAINT" => {
                let ok_val = (toks.len() == 3 && toks[2] == ".")
                    || (toks.len() == 4 && valid_read_color(toks[2]) && valid_read_symbol(toks[3]));
                if !ok_val {
                    return Err(format!("bad PAINT value in {ln:?}"));
                }
                let mut p = RegionGate {
                    s: toks[1].as_bytes(),
                    i: 0,
                    w: w as i64,
                    h: h as i64,
                    nodes: 0,
                };
                p.region(0)?;
                if p.i != toks[1].len() {
                    return Err(format!("trailing region text in {ln:?}"));
                }
            }
            "FILL" => {
                let ok = (toks.len() == 2 && toks[1] == ".")
                    || (toks.len() == 3 && valid_read_color(toks[1]) && valid_read_symbol(toks[2]));
                if !ok {
                    return Err(format!("bad FILL in {ln:?}"));
                }
            }
            "MIRRORX" | "MIRRORY" | "MIRRORBOTH" | "FLIPX" | "FLIPY" | "ROT90" => {
                if toks.len() != 1 {
                    return Err(format!("bad {head} line"));
                }
                if head == "ROT90" && w != h {
                    return Err("ROT90 needs square".into());
                }
            }
            "TILE" => {
                if toks.len() != 3 {
                    return Err("bad TILE".into());
                }
                let px = canon_int(toks[1]).ok_or("bad TILE px")?;
                let py = canon_int(toks[2]).ok_or("bad TILE py")?;
                if !(1..=w as i64).contains(&px) || !(1..=h as i64).contains(&py) {
                    return Err("TILE out of range".into());
                }
            }
            "SHIFT" => {
                if toks.len() != 3 {
                    return Err("bad SHIFT".into());
                }
                let dx = canon_int(toks[1]).ok_or("bad SHIFT dx")?;
                let dy = canon_int(toks[2]).ok_or("bad SHIFT dy")?;
                if dx.abs() >= w as i64 || dy.abs() >= h as i64 {
                    return Err("SHIFT outside grid extent".into());
                }
            }
            _ => return Err(format!("unhandled head {head}")),
        }
    }
    Ok((w, h))
}

/// READ-path regeneration: taught-grammar gate first, then the
/// fixed-mirror evaluator. Untaught rules are refused, never
/// accepted or stripped. (Internal round-trips keep using
/// [`regenerate_dsl`] / `description::regenerate_drawing`.)
pub fn regenerate_read(text: &str) -> Result<Drawing, String> {
    let (w, h) = gate_read_description(text)?;
    // SIZE/END with no operation lines: the empty drawing.
    if text.lines().filter(|l| !l.trim().is_empty()).count() == 2 {
        return Drawing::try_empty(w, h);
    }
    match regenerate_dsl(text) {
        Ok(d) => Ok(d),
        // A gate-passed description that regenerates the
        // all-empty drawing (SIZE/END, FILL ., erase-all) is
        // a valid taught answer with partial content, not a
        // form failure. The internal evaluator rejects empty
        // drawings for round-trip purposes; the READ path
        // must score them (honest-incorrect batches depend
        // on this). Caught by product remeasurement:
        // honest-incorrect official batch was 0/240.
        Err(e) if e.contains("empty drawing") => Drawing::try_empty(w, h),
        Err(e) => Err(e),
    }
}

/// Normalised description length (whitespace collapsed), the
/// length economy is computed over.
pub fn read_norm_len(text: &str) -> usize {
    text.lines()
        .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
        .filter(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join("\n")
        .chars()
        .count()
}

/// Economy ruler v2: min(1.25, reference/model) if correct,
/// else 0. Beating the search reference is visible (>1)
/// instead of capped away at 1.0.
pub fn read_economy(correct: bool, reference_len: usize, model_len: usize) -> f64 {
    if correct && model_len > 0 {
        (reference_len as f64 / model_len as f64).min(1.25)
    } else {
        0.0
    }
}

/// Size-aware gated-READ threshold tau(size), stated in the
/// prompt: 0.85 (max <= 5), 0.80 (max <= 8), else 0.75.
pub fn read_tau(w: usize, h: usize) -> f64 {
    let m = w.max(h);
    if m <= 5 {
        0.85
    } else if m <= 8 {
        0.80
    } else {
        0.75
    }
}

/// Pure rect-transcription shape: only FILL + PAINT of
/// rect/union-of-rects regions.
pub fn read_transcription_shape(text: &str) -> bool {
    for ln in text.lines().map(str::trim).filter(|l| !l.is_empty()) {
        if ln.starts_with("SIZE ") || ln == "END" || ln.starts_with("FILL ") {
            continue;
        }
        if let Some(rest) = ln.strip_prefix("PAINT ") {
            let region = rest.split(' ').next().unwrap_or("");
            let mut names_ok = true;
            let mut cur = String::new();
            for c in region.chars() {
                if c.is_ascii_alphabetic() {
                    cur.push(c);
                } else {
                    if !cur.is_empty() && cur != "rect" && cur != "union" {
                        names_ok = false;
                    }
                    cur.clear();
                }
            }
            if names_ok {
                continue;
            }
        }
        return false;
    }
    true
}

/// Gated READ verdict (diagnostic): correct AND economy2 >=
/// tau(size) AND model length beats the declared dumb-
/// transcription length ([`read_dumb_transcription_len`]) by
/// more than 1% AND (not transcription shape OR economy2 >=
/// 0.99). The length margin is the semantic gate: the
/// syntactic shape check alone was evaded at zero cost by
/// respelling one rect(...) as line(...) (same cells, same
/// length) or padding an identity TILE/SHIFT, turning a
/// fill+deviation transcription into gated "compression"
/// (BLUE D 2026-12-28: 4/49 discriminating tasks). BLUE D2
/// 2026-12-28 widened the dumb class itself: TILE/MIRROR +
/// deviation, region-algebra and greedy region-dictionary
/// spellings are mechanical search, not insight, and gated
/// 60/166, and 26/166 (best-of-all 84/166) before they were
/// counted in the dumb minimum; red's independent encoders
/// still gated 11/18 of the shrunken discriminating set
/// against that expansion, so the class also covers
/// largest-area rect cover, complement and single-union
/// spellings, all-period TILE/MIRROR with full-grid fill,
/// and subset region-dictionary set cover. A mechanical-length answer
/// is not compression evidence whatever primitives or search
/// spell it. Correctness itself is never
/// gated; this is the compression-evidence count, reported
/// on the discriminating denominator with raw counts beside it.
pub fn read_gated(
    correct: bool,
    economy: f64,
    w: usize,
    h: usize,
    text: &str,
    model_len: usize,
    dumb_len: usize,
) -> bool {
    correct
        && economy >= read_tau(w, h)
        && dumb_len > 0
        && model_len.saturating_mul(100) < dumb_len.saturating_mul(99)
        && (!read_transcription_shape(text) || economy >= 0.99)
}

// ---------- search-reference candidates (ruler v2) ----------
// Merged runs, fill+deviation, near-fold+patch, region
// algebra and greedy dictionary restarts, ported from the
// red/blue cycle-2 blue prototype. Every candidate is
// verified through the taught-grammar gate before it can
// become the reference; the reference is the shortest over
// this declared space, not a proven absolute minimum.
// Compute budget (declared): greedy+algebra run only when
// w*h <= 900 (product READ sizes are far below; larger
// drawings use strategies A-E + merged + near-fold).

fn cover_mask(m: &Mask) -> Vec<String> {
    let (h, w) = (m.len(), m[0].len());
    let mut used = vec![vec![false; w]; h];
    let mut rects = Vec::new();
    for y in 0..h {
        for x in 0..w {
            if used[y][x] || !m[y][x] {
                continue;
            }
            let mut x1 = x;
            while x1 + 1 < w && !used[y][x1 + 1] && m[y][x1 + 1] {
                x1 += 1;
            }
            let mut y1 = y;
            'grow: while y1 + 1 < h {
                for xx in x..=x1 {
                    if used[y1 + 1][xx] || !m[y1 + 1][xx] {
                        break 'grow;
                    }
                }
                y1 += 1;
            }
            for row in used.iter_mut().take(y1 + 1).skip(y) {
                for cell in row.iter_mut().take(x1 + 1).skip(x) {
                    *cell = true;
                }
            }
            rects.push(format!("rect({x},{y},{x1},{y1})"));
        }
    }
    rects
}

/// Balanced union tree: nesting depth log2(n), so a single
/// PAINT line can carry any cover within the depth-64 cap
/// (left-nested union_text must chunk at 64 and repeats the
/// PAINT/value suffix per chunk — a longer spelling of the
/// same cover that red's single-union encoders exploited).
fn union_balanced(regs: &[String]) -> String {
    if regs.is_empty() {
        return "sub(all,all)".into();
    }
    let mut level: Vec<String> = regs.to_vec();
    while level.len() > 1 {
        let mut next = Vec::new();
        let mut it = level.into_iter();
        loop {
            match (it.next(), it.next()) {
                (Some(a), Some(b)) => next.push(format!("union({a},{b})")),
                (Some(a), None) => next.push(a),
                _ => break,
            }
        }
        level = next;
    }
    level.pop().unwrap()
}

/// Greedy largest-area maximal-rectangle cover of a mask
/// (prefix-sum all-set check; tie-break scan order y0,x0,y1,x1
/// with strictly-greater area replacing, as in red's encoder).
/// Fewer rects than the scanline cover_mask on most masks.
/// Declared budget: callers use it only when w*h <= 900.
fn max_rect_cover_mask(m: &Mask) -> Vec<String> {
    let (h, w) = (m.len(), m[0].len());
    let mut covered = vec![vec![false; w]; h];
    let mut rects = Vec::new();
    loop {
        // Prefix sums of uncovered set cells.
        let mut ps = vec![vec![0usize; w + 1]; h + 1];
        for y in 0..h {
            for x in 0..w {
                ps[y + 1][x + 1] = ps[y][x + 1] + ps[y + 1][x] - ps[y][x]
                    + usize::from(m[y][x] && !covered[y][x]);
            }
        }
        let rect_sum = |x0: usize, y0: usize, x1: usize, y1: usize| {
            ps[y1 + 1][x1 + 1] + ps[y0][x0] - ps[y0][x1 + 1] - ps[y1 + 1][x0]
        };
        let mut best: Option<(usize, usize, usize, usize, usize)> = None;
        for y0 in 0..h {
            for x0 in 0..w {
                if covered[y0][x0] || !m[y0][x0] {
                    continue;
                }
                for y1 in y0..h {
                    for x1 in x0..w {
                        let area = (x1 - x0 + 1) * (y1 - y0 + 1);
                        if best.map(|b| area > b.0).unwrap_or(true)
                            && rect_sum(x0, y0, x1, y1) == area
                        {
                            best = Some((area, x0, y0, x1, y1));
                        }
                    }
                }
            }
        }
        match best {
            None => break,
            Some((_, x0, y0, x1, y1)) => {
                for row in covered.iter_mut().take(y1 + 1).skip(y0) {
                    for cell in row.iter_mut().take(x1 + 1).skip(x0) {
                        *cell = true;
                    }
                }
                rects.push(format!("rect({x0},{y0},{x1},{y1})"));
            }
        }
    }
    rects
}

fn deviation_lines(cur: &Grid, target: &Grid) -> Vec<String> {
    deviation_lines_cover(cur, target, true)
}

/// Deviation patch lines: one PAINT per value, balanced
/// single union. `max_rect` selects the largest-area cover
/// (within the w*h <= 900 budget) over the scanline cover;
/// both spellings are mechanical, so the dumb class takes
/// the shorter of the two wherever both are generated.
fn deviation_lines_cover(cur: &Grid, target: &Grid, max_rect: bool) -> Vec<String> {
    let (h, w) = (target.len(), target[0].len());
    let mut values: Vec<Cell> = Vec::new();
    for c in target.iter().flatten() {
        if !values.contains(c) {
            values.push(c.clone());
        }
    }
    let mut lines = Vec::new();
    for v in &values {
        let m: Mask = (0..h)
            .map(|y| {
                (0..w)
                    .map(|x| &target[y][x] == v && &cur[y][x] != v)
                    .collect()
            })
            .collect();
        let regs = if max_rect && w * h <= 900 {
            max_rect_cover_mask(&m)
        } else {
            cover_mask(&m)
        };
        if !regs.is_empty() {
            lines.push(format!("PAINT {} {}", union_balanced(&regs), val_text(v)));
        }
    }
    lines
}

fn dominant_cell(grid: &Grid) -> Cell {
    let mut counts: BTreeMap<Cell, usize> = BTreeMap::new();
    for c in grid.iter().flatten() {
        *counts.entry(c.clone()).or_default() += 1;
    }
    counts
        .into_iter()
        .max_by_key(|(_, n)| *n)
        .map(|(v, _)| v)
        .unwrap_or(None)
}

fn wrap_text(w: usize, h: usize, lines: &[String]) -> String {
    format!("SIZE {w} {h}\n{}\nEND", lines.join("\n"))
}

/// Fill-dominant + deviation transcription text (the copy
/// strategy the discriminating denominator is defined against).
pub fn fill_deviation_text(d: &Drawing) -> String {
    let grid = grid_of(d);
    let base = dominant_cell(&grid);
    let cur = vec![vec![base.clone(); d.width]; d.height];
    let mut lines = vec![format!("FILL {}", val_text(&base))];
    lines.extend(deviation_lines(&cur, &grid));
    wrap_text(d.width, d.height, &lines)
}

/// Shortest declared dumb-transcription length: the semantic
/// minimum normalised length over mechanical encoders that
/// need no pattern insight — fill+deviation (rect unions),
/// merged runs (both orientations), rect cover per value over
/// every base choice, per-run line(...) transcription
/// (horizontal and vertical, every base), per-cell
/// circle(x,y,0) transcription (every base), TILE/MIRROR
/// near-fold + deviation patch (every fold/tile the reference
/// search tries), region-algebra approximation + patch, and
/// the greedy region-dictionary search (32 restarts; algebra
/// and dictionary within the same declared w*h <= 900 compute
/// budget as the reference search). BLUE D2 2026-12-28: the
/// last three classes were outside the dumb class, so purely
/// mechanical spellings gated as compression evidence (red:
/// best-of-all dumb 84/166, TILE/MIRROR+deviation 60/166,
/// region-dictionary 26/166 discriminating tasks). A spelling
/// counts only if it passes the taught-grammar gate and
/// regenerates the drawing exactly, so the minimum is over
/// valid spellings, never over invalid shorter text. Declared
/// class, not a proven bound over all mechanical spellings: a
/// smarter mechanical spelling outside the class (or beyond
/// the w*h <= 900 budget) could be shorter, which is why the
/// gated margin and the discriminating denominator both use
/// the same 1% gap against this length.
pub fn read_dumb_transcription_len(d: &Drawing) -> usize {
    let grid = grid_of(d);
    let (w, h) = (d.width, d.height);
    let mut best = read_norm_len(&fill_deviation_text(d));
    let mut consider = |lines: Vec<String>| {
        let len = read_norm_len(&wrap_text(w, h, &lines));
        if len < best {
            best = len;
        }
    };
    consider(
        merged_runs_text(&grid, false)
            .lines()
            .skip(1)
            .filter(|l| *l != "END")
            .map(str::to_string)
            .collect(),
    );
    consider(
        merged_runs_text(&grid, true)
            .lines()
            .skip(1)
            .filter(|l| *l != "END")
            .map(str::to_string)
            .collect(),
    );
    let mut values: Vec<Cell> = Vec::new();
    for c in grid.iter().flatten() {
        if !values.contains(c) {
            values.push(c.clone());
        }
    }
    // No-fill rect cover, then every base choice.
    consider(paint_lines(&grid, &None));
    for base in &values {
        let head = vec![format!("FILL {}", val_text(base))];
        let mut lines = head.clone();
        lines.extend(paint_lines(&grid, base));
        consider(lines);
        // Per-run line transcription, horizontal and vertical.
        for vertical in [false, true] {
            let mut lines = head.clone();
            for v in &values {
                if v == base {
                    continue;
                }
                let mut regs: Vec<String> = Vec::new();
                if vertical {
                    for x in 0..w {
                        let mut y = 0;
                        while y < h {
                            if &grid[y][x] == v {
                                let y0 = y;
                                while y + 1 < h && &grid[y + 1][x] == v {
                                    y += 1;
                                }
                                regs.push(format!("line({x},{y0},{x},{y})"));
                            }
                            y += 1;
                        }
                    }
                } else {
                    for (y, row) in grid.iter().enumerate() {
                        let mut x = 0;
                        while x < w {
                            if &row[x] == v {
                                let x0 = x;
                                while x + 1 < w && &row[x + 1] == v {
                                    x += 1;
                                }
                                regs.push(format!("line({x0},{y},{x},{y})"));
                            }
                            x += 1;
                        }
                    }
                }
                for chunk in regs.chunks(32) {
                    lines.push(format!("PAINT {} {}", union_text(chunk), val_text(v)));
                }
            }
            consider(lines);
        }
        // Per-cell circle(x,y,0) transcription.
        let mut lines = head;
        for v in &values {
            if v == base {
                continue;
            }
            let regs: Vec<String> = (0..h)
                .flat_map(|y| (0..w).map(move |x| (x, y)))
                .filter(|&(x, y)| &grid[y][x] == v)
                .map(|(x, y)| format!("circle({x},{y},0)"))
                .collect();
            for chunk in regs.chunks(32) {
                lines.push(format!("PAINT {} {}", union_text(chunk), val_text(v)));
            }
        }
        consider(lines);
    }
    // Mechanical search spellings (BLUE D2): near-fold
    // TILE/MIRROR + deviation at any size (as in the reference
    // search), region algebra + greedy region dictionary
    // within the declared w*h <= 900 budget. Only spellings
    // that pass the taught gate and regenerate exactly count.
    let mut mechanical = near_fold_candidates(&grid);
    if w * h <= 900 {
        mechanical.extend(mechanical_candidates(&grid));
        mechanical.extend(region_algebra_candidates(&grid));
        mechanical.extend(greedy_search(&grid, 32));
    }
    for text in &mechanical {
        let len = read_norm_len(text);
        if len < best && regenerate_read(text).map(|r| &r == d).unwrap_or(false) {
            best = len;
        }
    }
    best
}

/// Discriminating task: the reference beats the declared
/// dumb-transcription length by more than 1% (previously:
/// fill+deviation economy2 < 0.99 only, which counted tasks
/// where a line-run transcription was already near-optimal
/// as compression evidence). Counting non-discriminating
/// tasks as compression evidence was the red leak; excluding
/// them from the gated denominator is the declared fix.
pub fn read_discriminating(d: &Drawing, reference_len: usize) -> bool {
    reference_len > 0
        && reference_len.saturating_mul(100) < read_dumb_transcription_len(d).saturating_mul(99)
}

fn merged_runs_text(grid: &Grid, transpose: bool) -> String {
    let (h, w) = (grid.len(), grid[0].len());
    let gg: Grid = if transpose {
        (0..w)
            .map(|x| (0..h).map(|y| grid[y][x].clone()).collect())
            .collect()
    } else {
        grid.to_vec()
    };
    let mut rects: Vec<(usize, usize, usize, usize, Cell)> = Vec::new();
    for (y, row) in gg.iter().enumerate() {
        let mut x = 0usize;
        while x < row.len() {
            if row[x].is_none() {
                x += 1;
                continue;
            }
            let x0 = x;
            let v = row[x].clone();
            while x + 1 < row.len() && row[x + 1] == v {
                x += 1;
            }
            let x1 = x;
            x += 1;
            if let Some(r) = rects
                .iter_mut()
                .find(|r| r.0 == x0 && r.2 == x1 && r.3 + 1 == y && r.4 == v)
            {
                r.3 = y;
            } else {
                rects.push((x0, y, x1, y, v));
            }
        }
    }
    let mut lines: Vec<String> = rects
        .iter()
        .map(|(x0, y0, x1, y1, v)| {
            if transpose {
                format!("PAINT rect({y0},{x0},{y1},{x1}) {}", val_text(v))
            } else {
                format!("PAINT rect({x0},{y0},{x1},{y1}) {}", val_text(v))
            }
        })
        .collect();
    if lines.is_empty() {
        lines.push("FILL .".into());
    }
    wrap_text(w, h, &lines)
}

fn near_fold_candidates(grid: &Grid) -> Vec<String> {
    let (h, w) = (grid.len(), grid[0].len());
    let mut bodies: Vec<Vec<String>> = Vec::new();
    for (cmd, dw, dh) in [
        ("MIRRORX", w.div_ceil(2), h),
        ("MIRRORY", w, h.div_ceil(2)),
        ("MIRRORBOTH", w.div_ceil(2), h.div_ceil(2)),
    ] {
        let sub: Grid = grid[..dh].iter().map(|r| r[..dw].to_vec()).collect();
        let mut variants = vec![paint_lines(&sub, &None)];
        let mut counts: BTreeMap<Cell, usize> = BTreeMap::new();
        for c in sub.iter().flatten() {
            *counts.entry(c.clone()).or_default() += 1;
        }
        for base in counts.keys() {
            let mut l = vec![format!("FILL {}", val_text(base))];
            l.extend(paint_lines(&sub, base));
            variants.push(l);
        }
        for mut l in variants {
            l.push(cmd.into());
            bodies.push(l);
        }
    }
    for py in 1..h {
        for px in 1..w {
            if px * py >= w * h / 2 {
                continue;
            }
            let sub: Grid = grid[..py].iter().map(|r| r[..px].to_vec()).collect();
            if sub.iter().flatten().all(|c| c.is_none()) {
                continue;
            }
            let mut l = paint_lines(&sub, &None);
            l.push(format!("TILE {px} {py}"));
            bodies.push(l);
            let base = dominant_cell(&sub);
            let mut l2 = vec![format!("FILL {}", val_text(&base))];
            l2.extend(paint_lines(&sub, &base));
            l2.push(format!("TILE {px} {py}"));
            bodies.push(l2);
        }
    }
    let mut out = Vec::new();
    for body in bodies {
        let text = wrap_text(w, h, &body);
        let cur: Grid = match regenerate_dsl(&text) {
            Ok(d) => grid_of(&d),
            Err(e) if e.contains("empty drawing") => vec![vec![None; w]; h],
            Err(_) => continue,
        };
        if cur.len() != h || cur[0].len() != w {
            continue;
        }
        let mut l = body;
        l.extend(deviation_lines(&cur, grid));
        out.push(wrap_text(w, h, &l));
    }
    out
}

/// Dominant cell with scan-order first-max tie-break (red's
/// encoder tie-break; dominant_cell's BTreeMap order differs
/// on ties, and the base choice changes spelling length).
fn dominant_scan(grid: &Grid) -> Cell {
    let mut values: Vec<Cell> = Vec::new();
    for c in grid.iter().flatten() {
        if !values.contains(c) {
            values.push(c.clone());
        }
    }
    let mut best: (usize, Cell) = (0, None);
    for v in values {
        let n = grid.iter().flatten().filter(|c| **c == v).count();
        if n > best.0 {
            best = (n, v);
        }
    }
    best.1
}

fn grid_values(grid: &Grid) -> Vec<Cell> {
    let mut values: Vec<Cell> = Vec::new();
    for c in grid.iter().flatten() {
        if !values.contains(c) {
            values.push(c.clone());
        }
    }
    values
}

fn mask_of_value(grid: &Grid, v: &Cell) -> Mask {
    grid.iter()
        .map(|row| row.iter().map(|c| c == v).collect())
        .collect()
}

/// Subset region dictionary for one grid size: frame/parity/
/// bands/circle/ring/steps spellings with exact masks from
/// the taught-grammar evaluator, deduplicated by mask keeping
/// the shortest spelling. Cached per size per thread (the
/// dictionary depends only on w,h). BLUE D2: red's subset
/// set-cover over this dictionary gated 6/18 discriminating
/// tasks against the previous dumb class, whose greedy
/// dictionary had no circle/ring/steps entries at all.
fn subset_dictionary(w: usize, h: usize) -> std::rc::Rc<Vec<(String, Vec<u64>)>> {
    thread_local! {
        static CACHE: std::cell::RefCell<
            std::collections::HashMap<(usize, usize), std::rc::Rc<Vec<(String, Vec<u64>)>>>,
        > = std::cell::RefCell::new(std::collections::HashMap::new());
    }
    if let Some(v) = CACHE.with(|c| c.borrow().get(&(w, h)).cloned()) {
        return v;
    }
    let words = (w * h).div_ceil(64);
    let mut by_mask: std::collections::HashMap<Vec<u64>, String> =
        std::collections::HashMap::new();
    // Masks computed directly with the evaluator's exact
    // semantics (frame/parity/bands/circle/ring formulas and
    // steps L-segments via line_cells); every candidate text
    // is still verified by regenerate_read before it can
    // count toward the dumb length or the reference, so a
    // mask/spelling mismatch can only lose a candidate.
    let mut push_mask = |expr: String, bits: Vec<u64>| {
        if bits.iter().any(|&b| b != 0) {
            let e = by_mask.entry(bits).or_insert_with(|| expr.clone());
            if expr.len() < e.len() {
                *e = expr;
            }
        }
    };
    let bits_of = |pred: &dyn Fn(usize, usize) -> bool| {
        let mut bits = vec![0u64; words];
        for y in 0..h {
            for x in 0..w {
                if pred(x, y) {
                    bits[(y * w + x) / 64] |= 1u64 << ((y * w + x) % 64);
                }
            }
        }
        bits
    };
    for t in 1..=3usize {
        let bits = bits_of(&|x, y| x < t || w - 1 - x < t || y < t || h - 1 - y < t);
        push_mask(format!("frame(0,0,{},{},{t})", w - 1, h - 1), bits);
    }
    for p in 0..2usize {
        let bits = bits_of(&|x, y| (x + y) % 2 == p);
        push_mask(format!("parity({p})"), bits);
    }
    for axis in ['x', 'y'] {
        for k in 1..=4usize {
            for phase in 0..2 * k {
                let bits = bits_of(&|x, y| {
                    let c = if axis == 'x' { x } else { y };
                    ((c + phase) / k) % 2 == 0
                });
                push_mask(format!("bands({axis},{k},{phase})"), bits);
            }
        }
    }
    for cy in 0..h as i64 {
        for cx in 0..w as i64 {
            for r in 1..=w.max(h) as i64 {
                let circle = bits_of(&|x, y| {
                    (x as i64 - cx).pow(2) + (y as i64 - cy).pow(2) <= r * r
                });
                push_mask(format!("circle({cx},{cy},{r})"), circle);
                let inner = (r - 1).max(0);
                let ring = bits_of(&|x, y| {
                    let d2 = (x as i64 - cx).pow(2) + (y as i64 - cy).pow(2);
                    d2 <= r * r && d2 > inner * inner
                });
                push_mask(format!("ring({cx},{cy},{r})"), ring);
            }
        }
    }
    for y0 in 0..h as i64 {
        for x0 in 0..w as i64 {
            for (dx, dy) in [(1i64, 1i64), (1, -1), (-1, 1), (-1, -1), (2, 1), (1, 2), (2, -1), (1, -2)] {
                for n in 2..=w.max(h) as i64 {
                    let mut bits = vec![0u64; words];
                    for k in 0..n {
                        let (x, y) = (x0 + k * dx, y0 + k * dy);
                        for (lx, ly) in line_cells(x, y, x + dx, y)
                            .into_iter()
                            .chain(line_cells(x + dx, y, x + dx, y + dy))
                        {
                            if lx >= 0 && ly >= 0 && (lx as usize) < w && (ly as usize) < h {
                                let i = ly as usize * w + lx as usize;
                                bits[i / 64] |= 1u64 << (i % 64);
                            }
                        }
                    }
                    push_mask(format!("steps({x0},{y0},{dx},{dy},{n})"), bits);
                }
            }
        }
    }
    let dict: Vec<(String, Vec<u64>)> =
        by_mask.into_iter().map(|(bits, expr)| (expr, bits)).collect();
    let rc = std::rc::Rc::new(dict);
    CACHE.with(|c| c.borrow_mut().insert((w, h), rc.clone()));
    rc
}

/// Mechanical-search candidates added by BLUE D2 after red's
/// independent encoders still gated 11/18 discriminating
/// tasks (best-of-all) against the first expansion: largest-
/// area rect cover per value (every base + no-fill),
/// complement sub(all,...) spelling, single-union run
/// transcription, all-period TILE and MIRROR with full-grid
/// dominant FILL + deviation patch (both cover variants),
/// and subset region-dictionary set cover (every base, both
/// remainder covers). Same candidates feed the reference
/// search, so discriminating = exact-rule strategies beat
/// all declared mechanical search by >1%. Declared budget
/// w*h <= 900, as for algebra/greedy.
fn mechanical_candidates(grid: &Grid) -> Vec<String> {
    let (h, w) = (grid.len(), grid[0].len());
    let values = grid_values(grid);
    let mut out: Vec<String> = Vec::new();
    // Largest-area rect cover, every base + no-fill, and
    // scanline fill+deviation (the max-rect deviation is
    // already fill_deviation_text / near-fold patch).
    for base in values.iter().map(Some).chain([None]) {
        let mut lines: Vec<String> = Vec::new();
        if let Some(b) = base {
            lines.push(format!("FILL {}", val_text(b)));
            let cur = vec![vec![b.clone(); w]; h];
            let mut scan = lines.clone();
            scan.extend(deviation_lines_cover(&cur, grid, false));
            out.push(wrap_text(w, h, &scan));
        }
        for v in &values {
            if Some(v) == base {
                continue;
            }
            let regs = max_rect_cover_mask(&mask_of_value(grid, v));
            if !regs.is_empty() {
                lines.push(format!("PAINT {} {}", union_balanced(&regs), val_text(v)));
            }
        }
        out.push(wrap_text(w, h, &lines));
    }
    // Complement spelling for two values, both ways.
    if values.len() == 2 {
        for (a, b) in [(&values[0], &values[1]), (&values[1], &values[0])] {
            let regs = max_rect_cover_mask(&mask_of_value(grid, a));
            let lines = vec![
                format!("FILL {}", val_text(a)),
                format!("PAINT sub(all,{}) {}", union_balanced(&regs), val_text(b)),
            ];
            out.push(wrap_text(w, h, &lines));
        }
    }
    // Single-union run transcription, every base, both axes.
    for base in &values {
        for vertical in [false, true] {
            let mut lines = vec![format!("FILL {}", val_text(base))];
            for v in &values {
                if v == base {
                    continue;
                }
                let mut regs: Vec<String> = Vec::new();
                if vertical {
                    for x in 0..w {
                        let mut y = 0;
                        while y < h {
                            if &grid[y][x] == v {
                                let y0 = y;
                                while y + 1 < h && &grid[y + 1][x] == v {
                                    y += 1;
                                }
                                regs.push(format!("line({x},{y0},{x},{y})"));
                            }
                            y += 1;
                        }
                    }
                } else {
                    for (y, row) in grid.iter().enumerate() {
                        let mut x = 0;
                        while x < w {
                            if &row[x] == v {
                                let x0 = x;
                                while x + 1 < w && &row[x + 1] == v {
                                    x += 1;
                                }
                                regs.push(format!("line({x0},{y},{x},{y})"));
                            }
                            x += 1;
                        }
                    }
                }
                if !regs.is_empty() {
                    lines.push(format!("PAINT {} {}", union_balanced(&regs), val_text(v)));
                }
            }
            out.push(wrap_text(w, h, &lines));
        }
    }
    // All-period TILE + deviation, full-grid dominant FILL
    // (both dominant tie-breaks), tile painted by largest-
    // area cover; deviation patch in both cover variants.
    let mut tile_bases = vec![dominant_cell(grid), dominant_scan(grid)];
    tile_bases.dedup();
    for base in &tile_bases {
        for px in 1..w {
            for py in 1..h {
                let mut lines = vec![format!("FILL {}", val_text(base))];
                for v in &values {
                    if v == base {
                        continue;
                    }
                    let m: Mask = (0..h)
                        .map(|y| {
                            (0..w)
                                .map(|x| x < px && y < py && &grid[y][x] == v)
                                .collect()
                        })
                        .collect();
                    let regs = max_rect_cover_mask(&m);
                    if !regs.is_empty() {
                        lines.push(format!(
                            "PAINT {} {}",
                            union_balanced(&regs),
                            val_text(v)
                        ));
                    }
                }
                lines.push(format!("TILE {px} {py}"));
                let sim: Grid = (0..h)
                    .map(|y| (0..w).map(|x| grid[y % py][x % px].clone()).collect())
                    .collect();
                for max_rect in [true, false] {
                    let mut l = lines.clone();
                    l.extend(deviation_lines_cover(&sim, grid, max_rect));
                    out.push(wrap_text(w, h, &l));
                }
            }
        }
    }
    // MIRROR + deviation, every base, both half conventions
    // (ceil half as in near-fold; strict half x*2<w as in
    // red's encoder), both deviation cover variants. The
    // simulated grid is the exact mirror-copy result:
    // filled source cells copy onto reflections, empty
    // never overwrites, FILL base is filled everywhere.
    for base in &values {
        for cmd in ["MIRRORX", "MIRRORY", "MIRRORBOTH"] {
            for strict in [false, true] {
                let in_half = |x: usize, y: usize| match (cmd, strict) {
                    ("MIRRORX", false) => x < w.div_ceil(2),
                    ("MIRRORX", true) => x * 2 < w,
                    ("MIRRORY", false) => y < h.div_ceil(2),
                    ("MIRRORY", true) => y * 2 < h,
                    (_, false) => x < w.div_ceil(2) && y < h.div_ceil(2),
                    _ => x * 2 < w && y * 2 < h,
                };
                let mut lines = vec![format!("FILL {}", val_text(base))];
                for v in &values {
                    if v == base {
                        continue;
                    }
                    let m: Mask = (0..h)
                        .map(|y| {
                            (0..w)
                                .map(|x| in_half(x, y) && &grid[y][x] == v)
                                .collect()
                        })
                        .collect();
                    let regs = max_rect_cover_mask(&m);
                    if !regs.is_empty() {
                        lines.push(format!(
                            "PAINT {} {}",
                            union_balanced(&regs),
                            val_text(v)
                        ));
                    }
                }
                lines.push(cmd.into());
                // Simulate: start from FILL+half paint, then
                // copy filled cells onto reflections.
                let mut sim: Grid = (0..h)
                    .map(|y| {
                        (0..w)
                            .map(|x| {
                                if in_half(x, y) {
                                    grid[y][x].clone()
                                } else {
                                    base.clone()
                                }
                            })
                            .collect()
                    })
                    .collect();
                let src = sim.clone();
                for y in 0..h {
                    for x in 0..w {
                        if src[y][x].is_some() {
                            let mx = if cmd != "MIRRORY" { w - 1 - x } else { x };
                            let my = if cmd != "MIRRORX" { h - 1 - y } else { y };
                            sim[my][mx] = src[y][x].clone();
                        }
                    }
                }
                for max_rect in [true, false] {
                    let mut l = lines.clone();
                    l.extend(deviation_lines_cover(&sim, grid, max_rect));
                    out.push(wrap_text(w, h, &l));
                }
            }
        }
    }
    // Subset region-dictionary set cover, every base: greedy
    // cells-per-char dictionary region contained in the
    // remaining target (red's rule, threshold 0.12), remainder
    // by largest-area or scanline rect cover, one PAINT per
    // value with balanced union.
    let dict = subset_dictionary(w, h);
    let words = (w * h).div_ceil(64);
    // Every base with FILL, plus a no-fill pass painting the
    // non-empty values (a bare PAINT union spelling is 7
    // chars shorter than FILL . + the same PAINT).
    let subset_bases: Vec<Option<&Cell>> =
        values.iter().map(Some).chain([None]).collect();
    for base in subset_bases {
        for max_rect in [true, false] {
            let mut lines: Vec<String> = match base {
                Some(b) => vec![format!("FILL {}", val_text(b))],
                None => Vec::new(),
            };
            for v in &values {
                if Some(v) == base || (base.is_none() && v.is_none()) {
                    continue;
                }
                let mut remaining = vec![0u64; words];
                for y in 0..h {
                    for x in 0..w {
                        if &grid[y][x] == v {
                            remaining[(y * w + x) / 64] |= 1u64 << ((y * w + x) % 64);
                        }
                    }
                }
                let mut regs: Vec<String> = Vec::new();
                loop {
                    let mut best: Option<(f64, &String, &Vec<u64>)> = None;
                    for (name, bits) in dict.iter() {
                        let cells: u32 = bits.iter().map(|b| b.count_ones()).sum();
                        if cells < 3 {
                            continue;
                        }
                        if bits
                            .iter()
                            .zip(remaining.iter())
                            .any(|(b, r)| b & !r != 0)
                        {
                            continue;
                        }
                        let score = cells as f64 / name.len() as f64;
                        if best.map(|(s, _, _)| score > s).unwrap_or(true) {
                            best = Some((score, name, bits));
                        }
                    }
                    match best {
                        Some((score, name, bits)) if score > 0.12 => {
                            for (r, b) in remaining.iter_mut().zip(bits.iter()) {
                                *r &= !b;
                            }
                            regs.push(name.clone());
                            if remaining.iter().all(|&r| r == 0) {
                                break;
                            }
                        }
                        _ => break,
                    }
                }
                if remaining.iter().any(|&r| r != 0) {
                    let m: Mask = (0..h)
                        .map(|y| {
                            (0..w)
                                .map(|x| remaining[(y * w + x) / 64] >> ((y * w + x) % 64) & 1 == 1)
                                .collect()
                        })
                        .collect();
                    if max_rect {
                        regs.extend(max_rect_cover_mask(&m));
                    } else {
                        regs.extend(cover_mask(&m));
                    }
                }
                if !regs.is_empty() {
                    lines.push(format!("PAINT {} {}", union_balanced(&regs), val_text(v)));
                }
            }
            out.push(wrap_text(w, h, &lines));
        }
    }
    out
}

fn region_mask_of(expr: &str, w: usize, h: usize) -> Option<Mask> {
    let text = format!("SIZE {w} {h}\nPAINT {expr} red *\nEND");
    regenerate_dsl(&text).ok().map(|d| {
        (0..h)
            .map(|y| (0..w).map(|x| d.at(x, y).is_some()).collect())
            .collect()
    })
}

fn expr_for_mask(m: &Mask, cache: &mut std::collections::HashMap<String, Option<Mask>>) -> String {
    let (h, w) = (m.len(), m[0].len());
    let exact = union_text(&cover_mask(m));
    let mut best = exact.clone();
    let mut best_len = best.len();
    let pts: Vec<(usize, usize)> = (0..h)
        .flat_map(|y| (0..w).map(move |x| (x, y)))
        .filter(|&(x, y)| m[y][x])
        .collect();
    if pts.is_empty() {
        return "sub(all,all)".into();
    }
    let (x0, x1) = (
        pts.iter().map(|p| p.0).min().unwrap(),
        pts.iter().map(|p| p.0).max().unwrap(),
    );
    let (y0, y1) = (
        pts.iter().map(|p| p.1).min().unwrap(),
        pts.iter().map(|p| p.1).max().unwrap(),
    );
    let mut approx: Vec<String> = vec![
        "all".into(),
        "parity(0)".into(),
        "parity(1)".into(),
        format!("rect({x0},{y0},{x1},{y1})"),
        format!("inter(rect({x0},{y0},{x1},{y1}),parity(0))"),
        format!("inter(rect({x0},{y0},{x1},{y1}),parity(1))"),
        format!("line({x0},{y0},{x1},{y1})"),
        format!("line({x0},{y1},{x1},{y0})"),
    ];
    for k in 2..=6usize {
        for phase in 0..k {
            approx.push(format!("bands(x,{k},{phase})"));
            approx.push(format!("bands(y,{k},{phase})"));
            approx.push(format!(
                "inter(rect({x0},{y0},{x1},{y1}),bands(x,{k},{phase}))"
            ));
            approx.push(format!(
                "inter(rect({x0},{y0},{x1},{y1}),bands(y,{k},{phase}))"
            ));
        }
    }
    for t in 1..=3usize {
        approx.push(format!("frame({x0},{y0},{x1},{y1},{t})"));
        approx.push(format!("frame(0,0,{},{},{t})", w - 1, h - 1));
    }
    let (cx, cy) = ((x0 + x1) / 2, (y0 + y1) / 2);
    for r in 0..=w.max(h) {
        approx.push(format!("circle({cx},{cy},{r})"));
        if r > 0 {
            approx.push(format!("ring({cx},{cy},{r})"));
        }
    }
    for rx in [
        ((x1 - x0) / 2).max(1),
        ((x1 - x0) / 2 + 1).max(1),
        (x1 - x0).max(1),
    ] {
        for ry in [
            ((y1 - y0) / 2).max(1),
            ((y1 - y0) / 2 + 1).max(1),
            (y1 - y0).max(1),
        ] {
            approx.push(format!("ellipse({cx},{cy},{rx},{ry})"));
        }
    }
    let left: Mask = (0..h)
        .map(|y| (0..w).map(|x| m[y][x] && x < w.div_ceil(2)).collect())
        .collect();
    let top: Mask = (0..h)
        .map(|y| (0..w).map(|x| m[y][x] && y < h.div_ceil(2)).collect())
        .collect();
    let quarter: Mask = (0..h)
        .map(|y| {
            (0..w)
                .map(|x| m[y][x] && x < w.div_ceil(2) && y < h.div_ceil(2))
                .collect()
        })
        .collect();
    for (sub, tf) in [(&left, "mx"), (&top, "my")] {
        let a = union_text(&cover_mask(sub));
        if a != "sub(all,all)" {
            approx.push(format!("union({a},{tf}({a}))"));
        }
    }
    let a = union_text(&cover_mask(&quarter));
    if a != "sub(all,all)" {
        approx.push(format!(
            "union(union({a},mx({a})),union(my({a}),mx(my({a}))))"
        ));
    }
    for k in 2..=4usize {
        let coarse: Mask = (0..h)
            .map(|y| {
                (0..w)
                    .map(|x| {
                        let (sx, sy) = (x * k, y * k);
                        sx < w && sy < h && m[sy][sx]
                    })
                    .collect()
            })
            .collect();
        let a = union_text(&cover_mask(&coarse));
        if a != "sub(all,all)" {
            approx.push(format!("scale({a},{k})"));
        }
    }
    for e in approx {
        if e.len() >= best_len + 40 {
            continue;
        }
        let key = format!("{w}x{h}:{e}");
        let am = cache
            .entry(key)
            .or_insert_with(|| region_mask_of(&e, w, h))
            .clone();
        let Some(am) = am else { continue };
        let add: Mask = (0..h)
            .map(|y| (0..w).map(|x| m[y][x] && !am[y][x]).collect())
            .collect();
        let del: Mask = (0..h)
            .map(|y| (0..w).map(|x| am[y][x] && !m[y][x]).collect())
            .collect();
        let mut cand = e.clone();
        let add_r = cover_mask(&add);
        if !add_r.is_empty() {
            if add_r.len() > 24 {
                continue;
            }
            cand = format!("union({cand},{})", union_text(&add_r));
        }
        let del_r = cover_mask(&del);
        if !del_r.is_empty() {
            if del_r.len() > 24 {
                continue;
            }
            cand = format!("sub({cand},{})", union_text(&del_r));
        }
        if cand.len() < best_len {
            if let Some(cm) = region_mask_of(&cand, w, h) {
                if cm == *m {
                    best = cand;
                    best_len = best.len();
                }
            }
        }
    }
    best
}

fn region_algebra_candidates(grid: &Grid) -> Vec<String> {
    let (h, w) = (grid.len(), grid[0].len());
    let mut cache = std::collections::HashMap::new();
    let mut values: Vec<Cell> = Vec::new();
    for c in grid.iter().flatten() {
        if !values.contains(c) {
            values.push(c.clone());
        }
    }
    let mut out = Vec::new();
    for base in &values {
        let mut lines = vec![format!("FILL {}", val_text(base))];
        for v in &values {
            if v == base {
                continue;
            }
            let m: Mask = grid
                .iter()
                .map(|row| row.iter().map(|c| c == v).collect())
                .collect();
            lines.push(format!(
                "PAINT {} {}",
                expr_for_mask(&m, &mut cache),
                val_text(v)
            ));
        }
        out.push(wrap_text(w, h, &lines));
    }
    let mut lines = Vec::new();
    for v in &values {
        if v.is_none() {
            continue;
        }
        let m: Mask = grid
            .iter()
            .map(|row| row.iter().map(|c| c == v).collect())
            .collect();
        lines.push(format!(
            "PAINT {} {}",
            expr_for_mask(&m, &mut cache),
            val_text(v)
        ));
    }
    if !lines.is_empty() {
        out.push(wrap_text(w, h, &lines));
    }
    out
}

/// Greedy dictionary search over the taught grammar (actions:
/// PAINT dictionary region/value + whole-grid ops), restarts
/// over the cost exponent. Mechanical compression, included
/// in the reference so it cannot saturate economy unseen.
fn greedy_search(grid: &Grid, restarts: usize) -> Vec<String> {
    let (h, w) = (grid.len(), grid[0].len());
    let ncell = w * h;
    let words = ncell.div_ceil(64);
    let bit = |x: usize, y: usize| y * w + x;
    let mut values: Vec<Cell> = Vec::new();
    for c in grid.iter().flatten() {
        if !values.contains(c) {
            values.push(c.clone());
        }
    }
    let target: Vec<Vec<u64>> = values
        .iter()
        .map(|v| {
            let mut m = vec![0u64; words];
            for y in 0..h {
                for x in 0..w {
                    if &grid[y][x] == v {
                        m[bit(x, y) / 64] |= 1u64 << (bit(x, y) % 64);
                    }
                }
            }
            m
        })
        .collect();
    let mut dict: Vec<(String, Vec<u64>)> = Vec::new();
    let mut add_region = |text: String, pred: &dyn Fn(usize, usize) -> bool| {
        let mut m = vec![0u64; words];
        for y in 0..h {
            for x in 0..w {
                if pred(x, y) {
                    m[bit(x, y) / 64] |= 1u64 << (bit(x, y) % 64);
                }
            }
        }
        if m.iter().any(|&v| v != 0) {
            dict.push((text, m));
        }
    };
    add_region("all".into(), &|_, _| true);
    for p in 0..2usize {
        add_region(format!("parity({p})"), &move |x, y| (x + y) % 2 == p);
    }
    for k in 2..=6usize {
        for phase in 0..k {
            add_region(format!("bands(x,{k},{phase})"), &move |x, _| {
                ((x + phase) / k) % 2 == 0
            });
            add_region(format!("bands(y,{k},{phase})"), &move |_, y| {
                ((y + phase) / k) % 2 == 0
            });
        }
    }
    for y0 in 0..h {
        for y1 in y0..h {
            for x0 in 0..w {
                for x1 in x0..w {
                    add_region(format!("rect({x0},{y0},{x1},{y1})"), &move |x, y| {
                        x >= x0 && x <= x1 && y >= y0 && y <= y1
                    });
                }
            }
        }
    }
    let mut boxes: Vec<(usize, usize, usize, usize)> = vec![
        (0, 0, w - 1, h - 1),
        (0, 0, w.div_ceil(2) - 1, h - 1),
        (0, 0, w - 1, h.div_ceil(2) - 1),
    ];
    for v in &values {
        let pts: Vec<(usize, usize)> = (0..h)
            .flat_map(|y| (0..w).map(move |x| (x, y)))
            .filter(|&(x, y)| &grid[y][x] == v)
            .collect();
        if !pts.is_empty() {
            boxes.push((
                pts.iter().map(|p| p.0).min().unwrap(),
                pts.iter().map(|p| p.1).min().unwrap(),
                pts.iter().map(|p| p.0).max().unwrap(),
                pts.iter().map(|p| p.1).max().unwrap(),
            ));
        }
    }
    for (x0, y0, x1, y1) in boxes {
        for p in 0..2usize {
            add_region(
                format!("inter(rect({x0},{y0},{x1},{y1}),parity({p}))"),
                &move |x, y| x >= x0 && x <= x1 && y >= y0 && y <= y1 && (x + y) % 2 == p,
            );
        }
        for k in 2..=4usize {
            for phase in 0..k {
                add_region(
                    format!("inter(rect({x0},{y0},{x1},{y1}),bands(x,{k},{phase}))"),
                    &move |x, y| {
                        x >= x0 && x <= x1 && y >= y0 && y <= y1 && ((x + phase) / k) % 2 == 0
                    },
                );
                add_region(
                    format!("inter(rect({x0},{y0},{x1},{y1}),bands(y,{k},{phase}))"),
                    &move |x, y| {
                        x >= x0 && x <= x1 && y >= y0 && y <= y1 && ((y + phase) / k) % 2 == 0
                    },
                );
            }
        }
        for t in 1..=3usize {
            add_region(format!("frame({x0},{y0},{x1},{y1},{t})"), &move |x, y| {
                x >= x0
                    && x <= x1
                    && y >= y0
                    && y <= y1
                    && (x - x0 < t || x1 - x < t || y - y0 < t || y1 - y < t)
            });
        }
    }
    // Exact speedups (reference unchanged): for a dictionary
    // region rm and target value mask tm, the greedy delta
    // gain-loss equals |rm&tm| - |rm&correct| exactly, so the
    // first term is precomputed once per (region, value) and
    // the second once per region per step. Cost powers are
    // cached by their exact integer cost and alpha bits; the
    // noise stream is consumed in the same order as before
    // (only for delta > 0 candidates, same loop order).
    let dict_target: Vec<Vec<i64>> = dict
        .iter()
        .map(|(_, rm)| {
            target
                .iter()
                .map(|tm| {
                    (0..words)
                        .map(|i| (rm[i] & tm[i]).count_ones() as i64)
                        .sum()
                })
                .collect()
        })
        .collect();
    let val_lens: Vec<usize> = values.iter().map(|v| val_text(v).len()).collect();
    let dict_max_target: Vec<i64> = dict_target
        .iter()
        .map(|row| row.iter().copied().max().unwrap_or(0))
        .collect();
    // Cost powers for every restart alpha and integer cost,
    // precomputed as a table (same f64 values as cost.powf).
    let alphas = [0.0f64, 0.3, 0.5, 0.7, 0.85, 1.0, 1.15, 1.3];
    let pow_table: Vec<Vec<f64>> = alphas
        .iter()
        .map(|&a| (0..=255usize).map(|c| (c as f64).powf(a)).collect())
        .collect();
    #[derive(Clone)]
    struct Op {
        line: String,
        kind: u8,
        a: i64,
        b: i64,
    }
    let mut ops: Vec<Op> = vec![
        Op {
            line: "MIRRORX".into(),
            kind: 0,
            a: 0,
            b: 0,
        },
        Op {
            line: "MIRRORY".into(),
            kind: 1,
            a: 0,
            b: 0,
        },
        Op {
            line: "MIRRORBOTH".into(),
            kind: 2,
            a: 0,
            b: 0,
        },
        Op {
            line: "FLIPX".into(),
            kind: 3,
            a: 0,
            b: 0,
        },
        Op {
            line: "FLIPY".into(),
            kind: 4,
            a: 0,
            b: 0,
        },
    ];
    if w == h {
        ops.push(Op {
            line: "ROT90".into(),
            kind: 5,
            a: 0,
            b: 0,
        });
    }
    for py in 2..h {
        for px in 2..w {
            if px * py <= w * h / 2 {
                ops.push(Op {
                    line: format!("TILE {px} {py}"),
                    kind: 6,
                    a: px as i64,
                    b: py as i64,
                });
            }
        }
    }
    for dy in -3..=3i64 {
        for dx in -3..=3i64 {
            if (dx != 0 || dy != 0) && dx.abs() < w as i64 && dy.abs() < h as i64 {
                ops.push(Op {
                    line: format!("SHIFT {dx} {dy}"),
                    kind: 7,
                    a: dx,
                    b: dy,
                });
            }
        }
    }
    let apply_op = |cur: &Grid, op: &Op| -> Grid {
        let mut out: Grid = vec![vec![None; w]; h];
        match op.kind {
            0..=2 => {
                out = cur.to_vec();
                for y in 0..h {
                    for x in 0..w {
                        if cur[y][x].is_none() {
                            continue;
                        }
                        if op.kind != 1 {
                            out[y][w - 1 - x] = cur[y][x].clone();
                        }
                        if op.kind != 0 {
                            out[h - 1 - y][x] = cur[y][x].clone();
                        }
                        if op.kind == 2 {
                            out[h - 1 - y][w - 1 - x] = cur[y][x].clone();
                        }
                    }
                }
            }
            3 => {
                for y in 0..h {
                    for x in 0..w {
                        out[y][x] = cur[y][w - 1 - x].clone();
                    }
                }
            }
            4 => {
                for y in 0..h {
                    for x in 0..w {
                        out[y][x] = cur[h - 1 - y][x].clone();
                    }
                }
            }
            5 => {
                for y in 0..h {
                    for x in 0..w {
                        out[x][w - 1 - y] = cur[y][x].clone();
                    }
                }
            }
            6 => {
                for y in 0..h {
                    for x in 0..w {
                        out[y][x] = cur[y % op.b as usize][x % op.a as usize].clone();
                    }
                }
            }
            _ => {
                for y in 0..h as i64 {
                    for x in 0..w as i64 {
                        let (nx, ny) = (x + op.a, y + op.b);
                        if nx >= 0 && ny >= 0 && nx < w as i64 && ny < h as i64 {
                            out[ny as usize][nx as usize] = cur[y as usize][x as usize].clone();
                        }
                    }
                }
            }
        }
        out
    };
    let mismatches = |cur: &Grid| -> usize {
        (0..h)
            .map(|y| (0..w).filter(|&x| cur[y][x] != grid[y][x]).count())
            .sum()
    };
    let mut results = Vec::new();
    for restart in 0..restarts {
        let alpha_idx = restart % alphas.len();
        let alpha = alphas[alpha_idx];
        let noise = if restart < alphas.len() { 0.0 } else { 0.15 };
        let mut rng_state =
            0x9e3779b97f4a7c15u64 ^ (restart as u64).wrapping_mul(0x2545F4914F6CDD1D);
        let mut next_rand = move || {
            rng_state ^= rng_state << 13;
            rng_state ^= rng_state >> 7;
            rng_state ^= rng_state << 17;
            (rng_state >> 11) as f64 / (1u64 << 53) as f64
        };
        let mut cur: Grid = vec![vec![None; w]; h];
        let mut lines: Vec<String> = Vec::new();
        let mut last_value: Option<usize> = None;
        let mut seen: std::collections::HashSet<Vec<Cell>> = std::collections::HashSet::new();
        for _step in 0..80 {
            let mm = mismatches(&cur);
            if mm == 0 {
                break;
            }
            let mut correct = vec![0u64; words];
            for y in 0..h {
                for x in 0..w {
                    if cur[y][x] == grid[y][x] {
                        correct[bit(x, y) / 64] |= 1u64 << (bit(x, y) % 64);
                    }
                }
            }
            let mut best: Option<(f64, usize, usize, i64)> = None;
            for (di, (text, rm)) in dict.iter().enumerate() {
                let rm_correct: i64 = (0..words)
                    .map(|i| (rm[i] & correct[i]).count_ones() as i64)
                    .sum();
                if dict_max_target[di] <= rm_correct {
                    continue;
                }
                for vi in 0..values.len() {
                    let delta = dict_target[di][vi] - rm_correct;
                    if delta <= 0 {
                        continue;
                    }
                    let merge_discount = if last_value == Some(vi) {
                        7usize
                    } else {
                        13usize
                    };
                    let cost_int = text.len() + merge_discount + val_lens[vi];
                    let cost_pow = if cost_int <= 255 {
                        pow_table[alpha_idx][cost_int]
                    } else {
                        (cost_int as f64).powf(alpha)
                    };
                    let mut score = delta as f64 / cost_pow;
                    if noise > 0.0 {
                        score *= 1.0 + noise * (next_rand() - 0.5);
                    }
                    if best.map(|b| score > b.0).unwrap_or(true) {
                        best = Some((score, di, vi, delta));
                    }
                }
            }
            let mut best_op: Option<(f64, usize, Grid)> = None;
            if !lines.is_empty() {
                for (oi, op) in ops.iter().enumerate() {
                    let nxt = apply_op(&cur, op);
                    let delta = mm as i64 - mismatches(&nxt) as i64;
                    if delta <= 0 {
                        continue;
                    }
                    let cost = op.line.len() as f64 + 1.0;
                    let score = delta as f64 / cost.powf(alpha);
                    if best_op.as_ref().map(|b| score > b.0).unwrap_or(true) {
                        best_op = Some((score, oi, nxt));
                    }
                }
            }
            let paint_score = best.map(|b| b.0).unwrap_or(f64::MIN);
            let op_score = best_op.as_ref().map(|b| b.0).unwrap_or(f64::MIN);
            if op_score > paint_score {
                let (_, oi, nxt) = best_op.unwrap();
                let flat: Vec<Cell> = nxt.iter().flatten().cloned().collect();
                if !seen.insert(flat) {
                    break;
                }
                lines.push(ops[oi].line.clone());
                cur = nxt;
                last_value = None;
            } else if let Some((_, di, vi, _)) = best {
                let (text, rm) = &dict[di];
                for y in 0..h {
                    for x in 0..w {
                        if rm[bit(x, y) / 64] >> (bit(x, y) % 64) & 1 == 1 {
                            cur[y][x] = values[vi].clone();
                        }
                    }
                }
                if last_value == Some(vi) {
                    if let Some(last) = lines.last_mut() {
                        let val = val_text(&values[vi]);
                        if let Some(region) = last
                            .strip_prefix("PAINT ")
                            .and_then(|r| r.strip_suffix(&format!(" {val}")))
                        {
                            let region = region.to_string();
                            *last = format!("PAINT union({region},{text}) {val}");
                        } else {
                            lines.push(format!("PAINT {text} {}", val_text(&values[vi])));
                        }
                    }
                } else {
                    lines.push(format!("PAINT {text} {}", val_text(&values[vi])));
                }
                last_value = Some(vi);
            } else {
                break;
            }
        }
        if mismatches(&cur) > 0 {
            lines.extend(deviation_lines(&cur, grid));
        }
        if lines.is_empty() {
            lines.push("FILL .".into());
        }
        results.push(wrap_text(w, h, &lines));
    }
    results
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
    /// Declared search space the reference is shortest over
    /// (not a proven absolute minimum).
    pub search_space: &'static str,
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
            for row in used.iter_mut().take(y1 + 1).skip(y) {
                for cell in row.iter_mut().take(x1 + 1).skip(x) {
                    *cell = true;
                }
            }
            rects.push(format!("rect({x},{y},{x1},{y1})"));
        }
    }
    rects
}

fn union_text(rects: &[String]) -> String {
    // Empty cover = taught empty region sub(all,all); the
    // untaught `none` region is rejected on the READ path.
    rects
        .iter()
        .cloned()
        .reduce(|a, b| format!("union({a},{b})"))
        .unwrap_or_else(|| "sub(all,all)".into())
}

fn paint_lines(grid: &Grid, base: &Cell) -> Vec<String> {
    let mut values: Vec<Cell> = Vec::new();
    for c in grid.iter().flatten() {
        if c != base && !values.contains(c) {
            values.push(c.clone());
        }
    }
    // Chunk unions at 64 rects (region depth cap is 64, so a
    // many-rect cover is never silently discarded).
    values
        .iter()
        .flat_map(|v| {
            rect_cover(grid, v)
                .chunks(64)
                .map(|chunk| format!("PAINT {} {}", union_text(chunk), val_text(v)))
                .collect::<Vec<_>>()
        })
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
    if depth == 1 {
        // Search reference (ruler v2): merged runs, near-fold
        // + patch; region algebra + greedy dictionary restarts
        // within the declared compute budget (w*h <= 900).
        out.push(merged_runs_text(&grid, false));
        out.push(merged_runs_text(&grid, true));
        out.extend(near_fold_candidates(&grid));
        if w * h <= 900 {
            out.extend(mechanical_candidates(&grid));
            out.extend(region_algebra_candidates(&grid));
            out.extend(greedy_search(&grid, 32));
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

/// Search reference (READ ruler v2): shortest description in
/// the declared search space (strategies A-E + merged runs +
/// near-fold+patch + region algebra + greedy dictionary
/// restarts 1-32 within the w*h <= 900 compute budget), every
/// candidate verified through the taught-grammar gate. The v1
/// canonical text is NOT a candidate (untaught on the READ
/// path); its length is kept only as a comparison field.
/// Shortest over the declared space, not a proven absolute
/// minimum.
pub fn encode_optimal(d: &Drawing) -> Result<Encoded, String> {
    crate::description::check_encodable(d)?;
    let old = crate::description::canonical_description(d)?;
    let mut cands = candidates(d, 1);
    let n = cands.len();
    cands.sort_by_key(|c| read_norm_len(c));
    cands.dedup();
    let best = cands
        .into_iter()
        .find(|c| regenerate_read(c).map(|r| &r == d).unwrap_or(false))
        .ok_or("no taught-grammar description regenerates drawing")?;
    Ok(Encoded {
        length: read_norm_len(&best),
        text: best,
        candidates_evaluated: n,
        exhaustive_over_declared_space: true,
        old_canonical_length: old.chars().count(),
        search_space: "A-E+merged-runs+near-fold-patch+region-algebra+greedy-dictionary-32 (w*h<=900; else A-E+merged+near-fold)",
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
        assert_eq!(regenerate_read(&e.text).unwrap(), d);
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
    fn random_roundtrip_taught_grammar_reference() {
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
            // Ruler v2: reference is taught-grammar only; it may
            // exceed the untaught v1 canonical length (declared).
            assert_eq!(regenerate_read(&e.text).unwrap(), d, "trial {trial}");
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

    #[test]
    fn adversarial_dsl_rejected_not_scored_or_panicking() {
        for text in [
            "SIZE 2 2\nPAINT rect(0,0,1,0) red *",               // no END
            "SIZE 2 2\nPAINT rect(0,0,1,0) red *\nEND\nGARBAGE", // junk after END
            "SIZE 9 9\nPAINT all blue #\nSIZE 2 2\nPAINT rect(0,0,1,0) red *\nEND",
            "SIZE 2 2\nPAINT all red,blue *\nEND", // corrupt colour
            "SIZE 2 2\nPAINT all red =\nEND",      // corrupt symbol
            "SIZE 2 2\nFILL red,blue *\nPAINT all red *\nEND", // overwritten corrupt
            "SIZE 2 2\nFRAME 0 0 1 1 1 red,blue *\nEND",
            "SIZE 100000 100000\nPAINT rect(0,0,1,0) red *\nEND", // huge grid
            "SIZE 2 2\nPAINT rect(-100000000,0,100000000,1) red *\nEND",
            "SIZE 2 2\nPAINT circle(0,0,4000000000) red *\nEND",
            "SIZE 2 2\nPAINT line(0,0,100000000,0) red *\nEND",
            "SIZE 2 2\nPAINT steps(0,0,1,0,100000000) red *\nEND",
            "SIZE 2 2\nPAINT rect(1,0,0,1) red *\nEND", // inverted rect
            "SIZE 2 2\nPAINT frame(0,0,1,1,0) red *\nEND", // zero thickness
            "SIZE 2 2\nPAINT parity(2) red *\nEND",
            "SIZE 2 2\nPAINT bands(z,1,0) red *\nEND",
            "SIZE 2 2\nPAINT scale(rect(0,0,1,1),0) red *\nEND",
            "SIZE 2 2\nPAINT rect(0,0,0,0) red *\nTILE 100 100\nEND",
        ] {
            assert!(regenerate_dsl(text).is_err(), "{text:?}");
        }
        // Deep nesting: clean Err, no stack overflow.
        let deep = format!(
            "SIZE 2 2\nPAINT {}rect(0,0,1,0){} red *\nEND",
            "not(".repeat(10_000),
            ")".repeat(10_000)
        );
        assert!(regenerate_dsl(&deep).is_err());
        // Overflow-prone but in-grammar values stay clean.
        assert!(
            regenerate_dsl("SIZE 2 2\nPAINT bands(x,1,9223372036854775807) red *\nEND").is_ok()
        );
        assert!(regenerate_dsl(
            "SIZE 2 2\nPAINT shift(rect(0,0,1,1),-9223372036854775808,0) red *\nEND"
        )
        .is_err()); // shifted entirely out: empty drawing
                    // Exact ideal stays exact; ragged encode errors cleanly.
        assert_eq!(
            regenerate_dsl("SIZE 2 2\nPAINT rect(0,0,1,0) red *\nEND")
                .unwrap()
                .n_filled(),
            2
        );
        let ragged = Drawing {
            width: 3,
            height: 2,
            cells: vec![vec![None], vec![None, None, None]],
        };
        assert!(encode_optimal(&ragged).is_err());
    }

    #[test]
    fn taught_dsl_lines_and_region_semantics() {
        // 2026-12-20 second audit: taught DSL whose only v2
        // line was one of these was rejected as unknown v1.
        for text in [
            "SIZE 3 1\nFILL red *\nSHIFT 1 0\nEND",
            "SIZE 2 2\nFILL red *\nFLIPY\nEND",
            "SIZE 2 2\nFILL red *\nMIRRORBOTH\nEND",
            "SIZE 3 3\nRING 1 1 1 red *\nEND",
            "SIZE 2 2\nRECT 0 0 1 0 red *\nEND",
            "SIZE 3 3\nPOLY 0,0 2,0 0,2 red *\nEND",
        ] {
            assert!(regenerate_dsl(text).is_ok(), "{text:?}");
        }
        // A v1 symbol literally named PAINT is not a DSL line.
        let d = regenerate_dsl("SIZE 2 2\nROW 0: 0-1 red PAINT\nEND").unwrap();
        assert_eq!(d.n_filled(), 2);
        for text in [
            // stray ")" after sugar arguments
            "SIZE 2 2\nPAINT all blue #\nRECT 0 0 1 0) red *\nEND",
            // degenerate steps / ring
            "SIZE 2 2\nPAINT steps(0,0,1,1,0) red *\nPAINT rect(0,0,1,0) blue #\nEND",
            "SIZE 2 2\nPAINT ring(0,0,0) red *\nPAINT rect(0,0,1,0) blue #\nEND",
        ] {
            assert!(regenerate_dsl(text).is_err(), "{text:?}");
        }
        // Negative bands phase is stripes, not a distorted
        // pattern: width 2, phase -1 paints x = 1,2,5.
        let d = regenerate_dsl("SIZE 6 1\nPAINT bands(x,2,-1) red *\nEND").unwrap();
        assert_eq!(
            d.rows_as_text(),
            vec![".,red=*,red=*,.,.,red=*".to_string()]
        );
        // Concave polygon: the notch stays empty (21 of 25,
        // previously the whole square).
        let d = regenerate_dsl("SIZE 5 5\nPAINT poly(0,0;4,0;4,4;2,2;0,4) red *\nEND").unwrap();
        assert_eq!(d.n_filled(), 21);
        assert!(d.at(2, 3).is_none() && d.at(1, 4).is_none() && d.at(3, 4).is_none());
    }

    #[test]
    fn extreme_coordinates_rejected_not_overflow() {
        for text in [
            "SIZE 3 3\nPAINT rect(-9223372036854775808,0,1,1) red *\nEND",
            "SIZE 3 3\nPAINT line(0,0,9223372036854775807,2) red *\nEND",
            "SIZE 3 3\nPAINT circle(-9223372036854775808,0,1) red *\nEND",
        ] {
            assert!(regenerate_dsl(text).is_err(), "{text:?}");
        }
    }

    #[test]
    fn read_gate_taught_only_and_mirror_copy_filled() {
        // Mirror copy-filled: sparse domain folds without erasing.
        let d = regenerate_read(
            "SIZE 3 3\nPAINT rect(0,0,1,0) red *\nPAINT rect(1,1,1,1) red *\nMIRRORY\nEND",
        )
        .unwrap();
        assert_eq!(d.n_filled(), 5);
        assert!(d.at(0, 2).is_some() && d.at(2, 0).is_none());
        // Taught regions/heads accepted.
        for region in [
            "all",
            "rect(0,0,1,1)",
            "frame(0,0,2,2,1)",
            "circle(1,1,1)",
            "ring(1,1,1)",
            "ellipse(1,1,1,1)",
            "line(0,0,2,2)",
            "steps(0,0,1,1,2)",
            "poly(0,0;2,0;0,2)",
            "parity(0)",
            "bands(x,2,1)",
            "union(all,rect(0,0,0,0))",
            "inter(all,parity(1))",
            "sub(all,rect(0,0,0,0))",
            "xor(all,parity(0))",
            "not(rect(0,0,0,0))",
            "shift(rect(0,0,0,0),1,1)",
            "mx(rect(0,0,0,0))",
            "my(rect(0,0,0,0))",
            "rot(rect(0,0,0,0))",
            "scale(rect(0,0,0,0),2)",
        ] {
            assert!(
                regenerate_read(&format!("SIZE 3 3\nPAINT {region} red *\nEND")).is_ok(),
                "{region}"
            );
        }
        // Untaught / non-canonical probes rejected, never scored.
        for text in [
            "SIZE 3 3\nROW 0: 0-1 red *\nEND",
            "SIZE 3 3\nRECT 0 0 1 0 red *\nEND",
            "SIZE 3 3\nPAINT none red *\nEND",
            "SIZE 3 3\nPAINT not(none) .\nPAINT all red *\nEND",
            "TASK T1\nSIZE 3 3\nFILL red *\nEND",
            "SEED 7\nSIZE 3 3\nFILL red *\nEND",
            "SIZE 3 3\nSHAPE line\nFILL red *\nEND",
            "SIZE  3 3\nFILL red *\nEND",
            "SIZE\t3 3\nFILL red *\nEND",
            "SIZE 03 3\nFILL red *\nEND",
            "SIZE +3 3\nFILL red *\nEND",
            "SIZE 3 3\nPAINT rect( 0,0,1,0) red *\nEND",
            "SIZE 3 3\nPAINT bands(x,2,4) red *\nEND",
            "SIZE 3 3\nPAINT rect(0,0,3,0) red *\nEND",
            "SIZE 3 3\nPAINT shift(rect(0,0,0,0),3,0) red *\nEND",
            "SIZE 4294967296 4294967296\nFILL red *\nEND",
            "SIZE 18446744073709551615 3\nFILL red *\nEND",
            "SIZE 3 3\nFILL red *\nEND\nEND",
            "SIZE 3 3\nSIZE 3 3\nFILL red *\nEND",
            "SIZE 3 3\npaint all red *\nEND",
        ] {
            assert!(regenerate_read(text).is_err(), "{text:?}");
        }
        // Declared equivalences: blank lines / CRLF / edge spaces.
        assert!(regenerate_read("\n  SIZE 2 2\r\n\r\nFILL red *\r\nEND\n").is_ok());
        // Empty-result taught descriptions are valid answers
        // (partial content), never form failures.
        for text in [
            "SIZE 3 3\nEND",
            "SIZE 3 3\nFILL .\nEND",
            "SIZE 3 3\nPAINT all .\nEND",
            "SIZE 3 3\nFILL red *\nPAINT all .\nEND",
        ] {
            let d = regenerate_read(text).unwrap();
            assert_eq!(d.n_filled(), 0, "{text:?}");
        }
        // Economy/tau/shape/gate semantics.
        assert_eq!(read_economy(true, 125, 100), 1.25);
        assert_eq!(read_economy(false, 125, 100), 0.0);
        assert_eq!(read_tau(5, 5), 0.85);
        assert_eq!(read_tau(8, 8), 0.80);
        assert_eq!(read_tau(13, 13), 0.75);
        let transcription = "SIZE 3 3\nFILL blue o\nPAINT rect(0,0,1,0) red *\nEND";
        assert!(read_transcription_shape(transcription));
        // Transcription-length answers never gate, whatever
        // primitive spells them (rect->line swap, identity pad).
        assert!(!read_gated(true, 0.90, 13, 13, transcription, 100, 100));
        assert!(!read_gated(true, 0.99, 13, 13, transcription, 100, 100));
        assert!(!read_gated(
            true,
            0.90,
            13,
            13,
            "SIZE 3 3\nFILL blue o\nPAINT line(0,0,1,0) red *\nEND",
            100,
            100
        ));
        // Beating dumb transcription by >1% at economy >= tau gates.
        assert!(read_gated(
            true,
            0.80,
            13,
            13,
            "SIZE 3 3\nPAINT parity(0) red *\nEND",
            98,
            100
        ));
        assert!(!read_gated(
            true,
            0.80,
            13,
            13,
            "SIZE 3 3\nPAINT parity(0) red *\nEND",
            99,
            100
        ));
    }

    /// BLUE D2 (2026-12-28) locked red measurement: mechanical
    /// spellings (TILE/MIRROR+deviation, region-dictionary
    /// greedy, region algebra, fill+deviation, merged runs,
    /// and the best of all of them) must never gate, because
    /// the dumb length is the semantic minimum over that whole
    /// class; the honest search reference must still gate on
    /// every discriminating task. Locked measurement set
    /// (declared before the repair, blue/D2.md): 44 drawings
    /// of these families; the permanent regression below is
    /// an 11-drawing subset of it (the full set takes minutes
    /// in debug because each drawing runs the mechanical
    /// search three times: reference, dumb, red spellings).
    #[test]
    fn read_dumb_class_covers_mechanical_spellings_locked() {
        let mut drawings: Vec<Drawing> = Vec::new();
        // Near-tile with deviations.
        for (px, py, w, h, dev) in [
            (3usize, 3usize, 9usize, 9usize, 1usize),
            (2, 3, 10, 9, 2),
        ] {
            let mut next = rng(0x71e5 ^ (px * 131 + py * 17 + w) as u64);
            let tile: Vec<Vec<bool>> = (0..py)
                .map(|_| (0..px).map(|_| next() % 2 == 0).collect())
                .collect();
            let mut blocks = Vec::new();
            for y in 0..h {
                for x in 0..w {
                    let mut on = tile[y % py][x % px];
                    if (x * 7 + y * 13) % 29 < dev && x >= px && y >= py {
                        on = !on;
                    }
                    if on {
                        blocks.push(Block::new(x, y, "red", "*"));
                    }
                }
            }
            drawings.push(Drawing::try_from_cells(w, h, blocks).unwrap());
        }
        // Near-mirror with deviations.
        for (w, h, dev) in [(9usize, 9usize, 1usize)] {
            let mut next = rng(0x9a11 ^ (w * 31 + h) as u64);
            let half: Vec<Vec<bool>> = (0..h)
                .map(|_| (0..w.div_ceil(2)).map(|_| next() % 2 == 0).collect())
                .collect();
            let mut blocks = Vec::new();
            for y in 0..h {
                for x in 0..w {
                    let sx = if x < w.div_ceil(2) { x } else { w - 1 - x };
                    let mut on = half[y][sx];
                    if (x * 5 + y * 11) % 31 < dev && x >= w.div_ceil(2) {
                        on = !on;
                    }
                    if on {
                        blocks.push(Block::new(x, y, "blue", "o"));
                    }
                }
            }
            drawings.push(Drawing::try_from_cells(w, h, blocks).unwrap());
        }
        // Exact-rule drawings (honest compression exists).
        for text in [
            "SIZE 12 12\nFILL blue o\nPAINT parity(0) red *\nEND",
            "SIZE 21 13\nPAINT bands(x,7,0) red *\nEND",
            "SIZE 13 13\nPAINT frame(0,0,12,12,2) red *\nEND",
            "SIZE 13 13\nPAINT circle(6,6,6) green #\nEND",
        ] {
            drawings.push(regenerate_read(text).unwrap());
        }
        // Random two-value drawings.
        for trial in 0..4u64 {
            let mut next = rng(0xd2d2_0000 ^ trial.wrapping_mul(0x9e37));
            let (w, h) = (6 + (next() % 7) as usize, 6 + (next() % 7) as usize);
            let mut blocks = Vec::new();
            for y in 0..h {
                for x in 0..w {
                    match next() % 4 {
                        0 => blocks.push(Block::new(x, y, "red", "*")),
                        1 => blocks.push(Block::new(x, y, "blue", "o")),
                        _ => {}
                    }
                }
            }
            if blocks.is_empty() {
                blocks.push(Block::new(0, 0, "red", "*"));
            }
            drawings.push(Drawing::try_from_cells(w, h, blocks).unwrap());
        }
        let (mut disc, mut honest_gated) = (0usize, 0usize);
        let (mut tile_mirror_gated, mut dict_gated, mut algebra_gated, mut mech_gated, mut best_gated) =
            (0usize, 0usize, 0usize, 0usize, 0usize);
        let mut dumb_above_mechanical = 0usize;
        for d in &drawings {
            let grid = grid_of(d);
            let reference = encode_optimal(d).unwrap();
            let dumb = read_dumb_transcription_len(d);
            let discriminating =
                reference.length.saturating_mul(100) < dumb.saturating_mul(99);
            if discriminating {
                disc += 1;
                let econ = read_economy(true, reference.length, reference.length);
                if read_gated(
                    true,
                    econ,
                    d.width,
                    d.height,
                    &reference.text,
                    reference.length,
                    dumb,
                ) {
                    honest_gated += 1;
                }
            }
            let classes: [Vec<String>; 4] = [
                near_fold_candidates(&grid),
                greedy_search(&grid, 32),
                region_algebra_candidates(&grid),
                mechanical_candidates(&grid),
            ];
            let mut any_gated = false;
            for (ci, texts) in classes.iter().enumerate() {
                for text in texts {
                    let len = read_norm_len(text);
                    // len >= dumb can neither violate the
                    // semantic minimum nor gate; only shorter
                    // spellings need exact verification.
                    if len >= dumb {
                        continue;
                    }
                    if regenerate_read(text).map(|r| &r != d).unwrap_or(true) {
                        continue;
                    }
                    // Semantic minimum: dumb never exceeds a
                    // valid mechanical spelling in the class.
                    if dumb > len {
                        dumb_above_mechanical += 1;
                    }
                    let econ = read_economy(true, reference.length, len);
                    if read_gated(true, econ, d.width, d.height, text, len, dumb) {
                        any_gated = true;
                        match ci {
                            0 => tile_mirror_gated += 1,
                            1 => dict_gated += 1,
                            2 => algebra_gated += 1,
                            _ => mech_gated += 1,
                        }
                        break;
                    }
                }
            }
            if any_gated {
                best_gated += 1;
            }
        }
        eprintln!(
            "BLUE D2 locked: tasks={} discriminating={disc} honest_gated={honest_gated} \
             tile_mirror_gated={tile_mirror_gated} dict_gated={dict_gated} \
             algebra_gated={algebra_gated} mechanical_gated={mech_gated} best_of_all_gated={best_gated} \
             dumb_above_mechanical={dumb_above_mechanical}",
            drawings.len()
        );
        assert_eq!(dumb_above_mechanical, 0, "dumb above a mechanical spelling");
        assert_eq!(tile_mirror_gated, 0, "TILE/MIRROR+deviation gated");
        assert_eq!(dict_gated, 0, "region-dictionary gated");
        assert_eq!(algebra_gated, 0, "region-algebra gated");
        assert_eq!(mech_gated, 0, "mechanical candidates gated");
        assert_eq!(best_gated, 0, "best-of-all dumb gated");
        assert!(disc > 0, "no discriminating tasks left");
        assert_eq!(honest_gated, disc, "honest reference must gate on discriminating tasks");
    }
}
