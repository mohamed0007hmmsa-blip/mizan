//! Orthogonal parameter axes for drawing tasks. Faithful port
//! of `engine/axes.py` (Mohamed, 2026-12-18).
//!
//! A task is a point in a product of INDEPENDENT axes, chosen
//! randomly per seed: language/script (Arabic, Latin
//! upper+lower, German with Ä/Ö/Ü/ä/ö/ü/ß, digits,
//! punctuation; extensible registry; scripts mixed in one
//! grid), drawing alphabet (one symbol; two symbols
//! body/dot, checker, or fg/bg; symbol+letter mixtures),
//! non-uniform scale (widen/narrow, exact forced sizes, never
//! clips), layout (row/column), meeting relations (between
//! flanking symbols, letter beside symbol, parts touching,
//! inside a frame -- each a machine-checkable predicate
//! stated in the prompt), and content.
//!
//! Construction is witness-first: segments compose through
//! the canonical glyph tables into the ideal. Uniqueness:
//! engine-private rules pin the ideal cell for cell;
//! `prove_unique` certifies per task and `unique=true` only
//! when certification actually ran and passed. The public
//! prompt states the question, never the bitmap.

use crate::semantic::{arabic_glyphs, glyph_rows, ARABIC_GLYPH_TABLE, LATIN_GLYPHS};
use engine_core::blocks::{is_valid_token, Block, Drawing, COLORS};
use engine_core::program::{Rule, Task};
use engine_core::pyrng::PyRandom;
use engine_uniqueness::propagate::prove_unique;
use engine_verify::verify::{verify_drawing, WriteResult};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashSet};
use std::time::Instant;

/// Inclusive bounding box (x0, y0, x1, y1).
pub type BBox = (i64, i64, i64, i64);

/// Input-size bounds for malformed-spec handling: absurd
/// scales, spacings, paddings, gaps or forced grid sizes are
/// clean errors, never overflow panics or giant allocations.
/// Generated tasks stay far below every bound (grids under
/// roughly 100x70, at most three segments).
const MAX_GRID_DIM: i64 = 10_000;
const MAX_GRID_CELLS: i64 = 1_000_000;
const MAX_SEGMENTS: usize = 10_000;
const MAX_TEXT_CHARS: usize = 100_000;

// ---------------------------------------------------------------------------
// Glyph tables beyond semantic.rs: Latin lowercase, German
// extensions, punctuation. '#' body ink, 'o' dot ink, '.' empty.
// ---------------------------------------------------------------------------

const LOWER: [(&str, [&str; 7]); 26] = [
    (
        "a",
        [
            ".....", ".....", ".####", "....#", ".####", "#...#", ".####",
        ],
    ),
    (
        "b",
        [
            "#....", "#....", "####.", "#...#", "#...#", "#...#", "####.",
        ],
    ),
    (
        "c",
        [
            ".....", ".....", ".###.", "#....", "#....", "#....", ".###.",
        ],
    ),
    (
        "d",
        [
            "....#", "....#", ".####", "#...#", "#...#", "#...#", ".####",
        ],
    ),
    (
        "e",
        [
            ".....", ".....", ".###.", "#...#", "#####", "#....", ".###.",
        ],
    ),
    (
        "f",
        [
            "..##.", ".#...", ".#...", "####.", ".#...", ".#...", ".#...",
        ],
    ),
    (
        "g",
        [
            ".....", ".....", ".####", "#...#", ".####", "....#", ".###.",
        ],
    ),
    (
        "h",
        [
            "#....", "#....", "####.", "#...#", "#...#", "#...#", "#...#",
        ],
    ),
    (
        "i",
        [
            "..o..", ".....", ".##..", "..#..", "..#..", "..#..", ".###.",
        ],
    ),
    (
        "j",
        [
            "...o.", ".....", "..##.", "...#.", "...#.", "#..#.", ".##..",
        ],
    ),
    (
        "k",
        [
            "#....", "#....", "#..#.", "#.#..", "##...", "#.#..", "#..#.",
        ],
    ),
    (
        "l",
        [
            ".##..", "..#..", "..#..", "..#..", "..#..", "..#..", ".###.",
        ],
    ),
    (
        "m",
        [
            ".....", ".....", "##.#.", "#.#.#", "#.#.#", "#.#.#", "#.#.#",
        ],
    ),
    (
        "n",
        [
            ".....", ".....", "####.", "#...#", "#...#", "#...#", "#...#",
        ],
    ),
    (
        "o",
        [
            ".....", ".....", ".###.", "#...#", "#...#", "#...#", ".###.",
        ],
    ),
    (
        "p",
        [
            ".....", ".....", "####.", "#...#", "####.", "#....", "#....",
        ],
    ),
    (
        "q",
        [
            ".....", ".....", ".####", "#...#", ".####", "....#", "....#",
        ],
    ),
    (
        "r",
        [
            ".....", ".....", "#.##.", "##..#", "#....", "#....", "#....",
        ],
    ),
    (
        "s",
        [
            ".....", ".....", ".####", "#....", ".###.", "....#", "####.",
        ],
    ),
    (
        "t",
        [
            ".#...", ".#...", "####.", ".#...", ".#...", ".#...", "..##.",
        ],
    ),
    (
        "u",
        [
            ".....", ".....", "#...#", "#...#", "#...#", "#...#", ".####",
        ],
    ),
    (
        "v",
        [
            ".....", ".....", "#...#", "#...#", "#...#", ".#.#.", "..#..",
        ],
    ),
    (
        "w",
        [
            ".....", ".....", "#...#", "#...#", "#.#.#", "#.#.#", ".#.#.",
        ],
    ),
    (
        "x",
        [
            ".....", ".....", "#...#", ".#.#.", "..#..", ".#.#.", "#...#",
        ],
    ),
    (
        "y",
        [
            ".....", ".....", "#...#", "#...#", ".#.#.", "..#..", ".#...",
        ],
    ),
    (
        "z",
        [
            ".....", ".....", "#####", "...#.", "..#..", ".#...", "#####",
        ],
    ),
];

const PUNCT: [(&str, &[&str]); 15] = [
    (
        ".",
        &[
            ".....", ".....", ".....", ".....", ".....", ".oo..", ".oo..",
        ],
    ),
    (
        ",",
        &[
            ".....", ".....", ".....", ".....", ".....", ".oo..", ".o...",
        ],
    ),
    (
        "!",
        &[
            "..#..", "..#..", "..#..", "..#..", ".....", "..o..", "..o..",
        ],
    ),
    (
        "?",
        &[
            ".###.", "#...#", "....#", "...#.", "..#..", ".....", "..o..",
        ],
    ),
    (
        ":",
        &[
            ".....", "..o..", "..o..", ".....", "..o..", "..o..", ".....",
        ],
    ),
    (
        ";",
        &[
            ".....", "..o..", "..o..", ".....", ".oo..", ".oo..", ".o...",
        ],
    ),
    (
        "'",
        &[
            "..#..", "..#..", ".#...", ".....", ".....", ".....", ".....",
        ],
    ),
    (
        "\"",
        &[
            ".#.#.", ".#.#.", ".....", ".....", ".....", ".....", ".....",
        ],
    ),
    (
        "(",
        &[
            "...#.", "..#..", ".#...", ".#...", ".#...", "..#..", "...#.",
        ],
    ),
    (
        ")",
        &[
            ".#...", "..#..", "...#.", "...#.", "...#.", "..#..", ".#...",
        ],
    ),
    (
        "/",
        &[
            "....#", "....#", "...#.", "..#..", ".#...", "#....", "#....",
        ],
    ),
    (
        "-",
        &[
            ".....", ".....", ".....", "#####", ".....", ".....", ".....",
        ],
    ),
    (
        "+",
        &[
            ".....", "..#..", "..#..", "#####", "..#..", "..#..", ".....",
        ],
    ),
    (
        "=",
        &[
            ".....", ".....", "#####", ".....", "#####", ".....", ".....",
        ],
    ),
    (
        "*",
        &[
            ".....", ".#.#.", "..#..", "#####", "..#..", ".#.#.", ".....",
        ],
    ),
];

fn rows_of(pairs: &[(&str, &[&str])]) -> Vec<(String, Vec<String>)> {
    pairs
        .iter()
        .map(|(ch, rows)| (ch.to_string(), rows.iter().map(|r| r.to_string()).collect()))
        .collect()
}

fn upper_glyphs() -> Vec<(String, Vec<String>)> {
    "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
        .chars()
        .map(|ch| {
            let s = ch.to_string();
            let rows = glyph_rows(&s)
                .expect("Latin glyph")
                .iter()
                .map(|r| r.to_string())
                .collect();
            (s, rows)
        })
        .collect()
}

fn lower_glyphs() -> Vec<(String, Vec<String>)> {
    LOWER
        .iter()
        .map(|(ch, rows)| (ch.to_string(), rows.iter().map(|r| r.to_string()).collect()))
        .collect()
}

fn digit_glyphs() -> Vec<(String, Vec<String>)> {
    "0123456789"
        .chars()
        .map(|ch| {
            let s = ch.to_string();
            let rows = glyph_rows(&s)
                .expect("digit glyph")
                .iter()
                .map(|r| r.to_string())
                .collect();
            (s, rows)
        })
        .collect()
}

fn arabic_glyph_map() -> Vec<(String, Vec<String>)> {
    ARABIC_GLYPH_TABLE
        .iter()
        .map(|(ch, rows)| (ch.to_string(), rows.iter().map(|r| r.to_string()).collect()))
        .collect()
}

fn space_glyph() -> (String, Vec<String>) {
    let rows = LATIN_GLYPHS
        .iter()
        .find(|(ch, _)| *ch == " ")
        .unwrap()
        .1
        .iter()
        .map(|r| r.to_string())
        .collect();
    (" ".to_string(), rows)
}

/// German extensions: diaeresis dots are 'o' ink on their own
/// row above the base letter (5x8); sharp-s is its own 5x8.
fn german_ext() -> Vec<(String, Vec<String>)> {
    let umlaut = |base: Vec<String>| -> Vec<String> {
        let mut rows = vec![".o.o.".to_string()];
        rows.extend(base);
        rows
    };
    let upper = upper_glyphs();
    let lower = lower_glyphs();
    let get = |table: &[(String, Vec<String>)], ch: &str| -> Vec<String> {
        table.iter().find(|(c, _)| c == ch).unwrap().1.clone()
    };
    vec![
        ("Ä".to_string(), umlaut(get(&upper, "A"))),
        ("Ö".to_string(), umlaut(get(&upper, "O"))),
        ("Ü".to_string(), umlaut(get(&upper, "U"))),
        ("ä".to_string(), umlaut(get(&lower, "a"))),
        ("ö".to_string(), umlaut(get(&lower, "o"))),
        ("ü".to_string(), umlaut(get(&lower, "u"))),
        (
            "ß".to_string(),
            [
                "..##.", ".#..#", ".#...", ".###.", ".#..#", ".#..#", ".#..#", ".##..",
            ]
            .iter()
            .map(|r| r.to_string())
            .collect(),
        ),
    ]
}

fn merge_glyphs(tables: Vec<Vec<(String, Vec<String>)>>) -> Vec<(String, Vec<String>)> {
    // Python dict merge {**a, **b}: later value wins, position
    // of first insertion kept.
    let mut out: Vec<(String, Vec<String>)> = Vec::new();
    for table in tables {
        for (ch, rows) in table {
            if let Some(entry) = out.iter_mut().find(|(c, _)| *c == ch) {
                entry.1 = rows;
            } else {
                out.push((ch, rows));
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Script registry (extensible, injectivity-validated)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
/// Script record (see the module documentation).
pub struct Script {
    /// Name.
    pub name: String,
    /// Glyph table in registration (dict) order.
    pub glyphs: Vec<(String, Vec<String>)>,
    /// Whether the script is written right-to-left.
    pub rtl: bool,
    /// Whether this is a builtin.
    pub builtin: bool,
}

impl Script {
    /// Glyph rows for a character, if known.
    pub fn glyph(&self, ch: &str) -> Option<&Vec<String>> {
        self.glyphs
            .iter()
            .find(|(c, _)| c == ch)
            .map(|(_, rows)| rows)
    }
    /// Whether this contains the value.
    pub fn contains(&self, ch: &str) -> bool {
        self.glyph(ch).is_some()
    }
}

/// Builtin scripts.
pub const BUILTIN_SCRIPTS: [&str; 5] = ["arabic", "latin", "german", "digits", "punctuation"];

thread_local! {
    static SCRIPTS: RefCell<Option<Vec<Script>>> = const { RefCell::new(None) };
}

fn with_scripts<R>(f: impl FnOnce(&mut Vec<Script>) -> R) -> R {
    SCRIPTS.with(|cell| {
        let mut guard = cell.borrow_mut();
        if guard.is_none() {
            *guard = Some(Vec::new());
            let scripts = guard.as_mut().unwrap();
            register_builtins(scripts);
        }
        f(guard.as_mut().unwrap())
    })
}

fn register_builtins(scripts: &mut Vec<Script>) {
    let arabic = arabic_glyph_map();
    let latin = merge_glyphs(vec![upper_glyphs(), lower_glyphs(), vec![space_glyph()]]);
    let german = merge_glyphs(vec![
        upper_glyphs(),
        lower_glyphs(),
        german_ext(),
        vec![space_glyph()],
    ]);
    let digits = digit_glyphs();
    let punct = rows_of(&PUNCT);
    for (name, glyphs, rtl) in [
        ("arabic", arabic, true),
        ("latin", latin, false),
        ("german", german, false),
        ("digits", digits, false),
        ("punctuation", punct, false),
    ] {
        register_into(scripts, name, &glyphs, rtl, false).expect("builtin script registration");
    }
}

fn validate_glyphs(
    name: &str,
    glyphs: &[(String, Vec<String>)],
) -> Result<Vec<(String, Vec<String>)>, String> {
    if glyphs.is_empty() {
        return Err(format!(
            "script {}: empty glyph table",
            engine_core::py_repr_str(name)
        ));
    }
    let mut out: Vec<(String, Vec<String>)> = Vec::new();
    let mut by_bitmap: Vec<(Vec<String>, String)> = Vec::new();
    for (ch, rows) in glyphs {
        // A Vec table (unlike a Python dict) can repeat a key;
        // silently keeping the last bitmap would register a
        // different script than the one supplied.
        if out.iter().any(|(c, _)| c == ch) {
            return Err(format!(
                "script {}: glyph key {} is repeated",
                engine_core::py_repr_str(name),
                engine_core::py_repr_str(ch)
            ));
        }
        if ch.chars().count() != 1 {
            return Err(format!(
                "script {}: glyph key {} is not one character",
                engine_core::py_repr_str(name),
                engine_core::py_repr_str(ch)
            ));
        }
        if rows.is_empty() || rows.iter().any(|r| r.is_empty()) {
            return Err(format!(
                "script {}: glyph {} has no rows",
                engine_core::py_repr_str(name),
                engine_core::py_repr_str(ch)
            ));
        }
        let widths: BTreeSet<usize> = rows.iter().map(|r| r.chars().count()).collect();
        if widths.len() != 1 {
            return Err(format!(
                "script {}: glyph {} rows are not rectangular",
                engine_core::py_repr_str(name),
                engine_core::py_repr_str(ch)
            ));
        }
        if !rows.iter().all(|r| r.chars().all(|c| "#o.".contains(c))) {
            return Err(format!(
                "script {}: glyph {} uses ink outside '#o.'",
                engine_core::py_repr_str(name),
                engine_core::py_repr_str(ch)
            ));
        }
        let has_ink = rows.iter().any(|r| r.contains('#') || r.contains('o'));
        if !has_ink && ch != " " {
            return Err(format!(
                "script {}: glyph {} is inkless (only space may be)",
                engine_core::py_repr_str(name),
                engine_core::py_repr_str(ch)
            ));
        }
        if let Some((_, other)) = by_bitmap.iter().find(|(b, _)| b == rows) {
            return Err(format!(
                "script {}: glyphs {} and {} share one bitmap -- ambiguous, rejected",
                engine_core::py_repr_str(name),
                engine_core::py_repr_str(other),
                engine_core::py_repr_str(ch)
            ));
        }
        by_bitmap.push((rows.clone(), ch.clone()));
        if let Some(entry) = out.iter_mut().find(|(c, _)| c == ch) {
            entry.1 = rows.clone();
        } else {
            out.push((ch.clone(), rows.clone()));
        }
    }
    Ok(out)
}

fn register_into(
    scripts: &mut Vec<Script>,
    name: &str,
    glyphs: &[(String, Vec<String>)],
    rtl: bool,
    replace: bool,
) -> Result<Script, String> {
    if name.is_empty() || name.chars().any(|c| c.is_whitespace()) {
        return Err(format!(
            "script name {} is not a plain token",
            engine_core::py_repr_str(name)
        ));
    }
    // Builtin scripts are the canonical glyph tables every
    // generated task relies on; unregister already refuses to
    // remove one, and replace must not redefine one either
    // (a prompt saying "digits" would draw arbitrary glyphs).
    if BUILTIN_SCRIPTS.contains(&name) && scripts.iter().any(|s| s.name == name) {
        return Err(format!(
            "builtin script {} cannot be replaced",
            engine_core::py_repr_str(name)
        ));
    }
    if scripts.iter().any(|s| s.name == name) && !replace {
        return Err(format!(
            "script {} already registered (pass replace=True)",
            engine_core::py_repr_str(name)
        ));
    }
    let clean = validate_glyphs(name, glyphs)?;
    for other in scripts.iter() {
        if other.name == name {
            continue;
        }
        for (ch, rows) in &clean {
            if let Some(existing) = other.glyph(ch) {
                if existing != rows {
                    return Err(format!(
                        "character {} already has a different glyph \
                         in script {} -- ambiguous, rejected",
                        engine_core::py_repr_str(ch),
                        engine_core::py_repr_str(&other.name)
                    ));
                }
            }
        }
    }
    let script = Script {
        name: name.to_string(),
        glyphs: clean,
        rtl,
        builtin: BUILTIN_SCRIPTS.contains(&name),
    };
    if let Some(entry) = scripts.iter_mut().find(|s| s.name == name) {
        *entry = script.clone();
    } else {
        scripts.push(script.clone());
    }
    Ok(script)
}

/// Register a script's glyph table. Rejects duplicate bitmaps
/// within the script, malformed bitmaps, inkless non-space
/// glyphs, and a character that already exists in another
/// script with a DIFFERENT bitmap (sharing the identical
/// bitmap, as German shares Latin, is allowed).
pub fn register_script(
    name: &str,
    glyphs: &[(String, Vec<String>)],
    rtl: bool,
    replace: bool,
) -> Result<Script, String> {
    with_scripts(|scripts| register_into(scripts, name, glyphs, rtl, replace))
}

/// Unregister script.
pub fn unregister_script(name: &str) -> Result<(), String> {
    with_scripts(|scripts| {
        let pos = scripts.iter().position(|s| s.name == name);
        match pos {
            None => Err(format!(
                "no script {} registered",
                engine_core::py_repr_str(name)
            )),
            Some(i) => {
                if scripts[i].builtin {
                    return Err(format!(
                        "builtin script {} cannot be removed",
                        engine_core::py_repr_str(name)
                    ));
                }
                scripts.remove(i);
                Ok(())
            }
        }
    })
}

/// List the scripts.
pub fn list_scripts() -> Vec<String> {
    with_scripts(|scripts| scripts.iter().map(|s| s.name.clone()).collect())
}

fn py_repr_str_tuple(items: &[String]) -> String {
    let inner: Vec<String> = items.iter().map(|s| engine_core::py_repr_str(s)).collect();
    if inner.len() == 1 {
        format!("({},)", inner[0])
    } else {
        format!("({})", inner.join(", "))
    }
}

/// Look up the script.
pub fn get_script(name: &str) -> Result<Script, String> {
    with_scripts(|scripts| {
        scripts
            .iter()
            .find(|s| s.name == name)
            .cloned()
            .ok_or_else(|| {
                format!(
                    "no script {} registered; have {}",
                    engine_core::py_repr_str(name),
                    py_repr_str_tuple(&scripts.iter().map(|s| s.name.clone()).collect::<Vec<_>>())
                )
            })
    })
}

/// Canonical bitmap for `ch` (in `script` if given, else the
/// first registered script containing it). Err -- never
/// substitutes a look-alike.
pub fn glyph_rows_axes(ch: &str, script: Option<&str>) -> Result<Vec<String>, String> {
    if let Some(script) = script {
        let found = get_script(script)?;
        return found.glyph(ch).cloned().ok_or_else(|| {
            format!(
                "no glyph for {} in script {}",
                engine_core::py_repr_str(ch),
                engine_core::py_repr_str(script)
            )
        });
    }
    with_scripts(|scripts| {
        for s in scripts.iter() {
            if let Some(rows) = s.glyph(ch) {
                return Ok(rows.clone());
            }
        }
        Err(format!(
            "no canonical glyph for {} in any script",
            engine_core::py_repr_str(ch)
        ))
    })
}

/// Find glyph.
pub fn find_glyph(ch: &str) -> Result<(String, Vec<String>), String> {
    with_scripts(|scripts| {
        for s in scripts.iter() {
            if let Some(rows) = s.glyph(ch) {
                return Ok((s.name.clone(), rows.clone()));
            }
        }
        Err(format!(
            "no canonical glyph for {} in any script",
            engine_core::py_repr_str(ch)
        ))
    })
}

// ---------------------------------------------------------------------------
// Composition: segments x non-uniform scale x layout
// ---------------------------------------------------------------------------

/// One run of text in one script.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Segment {
    /// Script name.
    pub script: String,
    /// Text.
    pub text: String,
}

impl Segment {
    /// Construct a new value.
    pub fn new(script: &str, text: &str) -> Segment {
        Segment {
            script: script.to_string(),
            text: text.to_string(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
/// Cell info record (see the module documentation).
pub struct CellInfo {
    /// Ink cells.
    pub ink: char, // '#' body or 'o' dot
    /// Segment record.
    pub segment: usize,
    /// Script name.
    pub script: String,
    /// Character.
    pub char: String,
}

#[derive(Clone, Debug, PartialEq)]
/// Composed record (see the module documentation).
pub struct Composed {
    /// Ink cells in Python dict insertion order.
    pub cells: Vec<((i64, i64), CellInfo)>,
    /// Grid width in cells.
    pub width: i64,
    /// Grid height in cells.
    pub height: i64,
    /// Segment bounding boxes (inclusive).
    pub segment_bboxes: Vec<BBox>,
    /// Text segments.
    pub segments: Vec<Segment>,
}

impl Composed {
    /// Cell at the position, if any.
    pub fn cell(&self, x: i64, y: i64) -> Option<&CellInfo> {
        self.cells
            .iter()
            .find(|((cx, cy), _)| *cx == x && *cy == y)
            .map(|(_, info)| info)
    }
}

/// One element of a segments argument (Python: Segment | str |
/// (script, text) tuple).
#[derive(Clone, Debug, PartialEq)]
pub enum SegmentArg {
    /// Segment variant.
    Segment(Segment),
    /// Text variant.
    Text(String),
    /// Pair variant.
    Pair(String, String),
}

/// The `segments` argument of an [`AxesSpec`] (Python: str |
/// sequence of Segment/str/tuple).
#[derive(Clone, Debug, PartialEq)]
pub enum SpecSegments {
    /// Text variant.
    Text(String),
    /// List variant.
    List(Vec<SegmentArg>),
}

/// Coerce segments.
pub fn coerce_segments(segments: &SpecSegments) -> Result<Vec<Segment>, String> {
    let out = match segments {
        SpecSegments::Text(text) => {
            if text.chars().count() > MAX_TEXT_CHARS {
                return Err(format!("text exceeds {MAX_TEXT_CHARS} characters"));
            }
            auto_segments(text)?
        }
        SpecSegments::List(list) => {
            if list.len() > MAX_SEGMENTS {
                return Err(format!("more than {MAX_SEGMENTS} segments"));
            }
            let mut out: Vec<Segment> = Vec::new();
            for seg in list {
                match seg {
                    SegmentArg::Segment(s) => out.push(s.clone()),
                    SegmentArg::Text(t) => {
                        if t.chars().count() > MAX_TEXT_CHARS {
                            return Err(format!("text exceeds {MAX_TEXT_CHARS} characters"));
                        }
                        out.extend(auto_segments(t)?)
                    }
                    SegmentArg::Pair(script, text) => out.push(Segment::new(script, text)),
                }
                if out.len() > MAX_SEGMENTS {
                    return Err(format!("more than {MAX_SEGMENTS} segments"));
                }
            }
            out
        }
    };
    if out.is_empty() {
        return Err("at least one segment required".to_string());
    }
    if out.iter().map(|s| s.text.chars().count()).sum::<usize>() > MAX_TEXT_CHARS {
        return Err(format!("text exceeds {MAX_TEXT_CHARS} characters"));
    }
    Ok(out)
}

/// Split mixed text into per-script runs: Arabic -> arabic,
/// German extensions -> german, digits -> digits, punctuation
/// -> punctuation, everything else -> latin.
pub fn auto_segments(text: &str) -> Result<Vec<Segment>, String> {
    if text.is_empty() {
        return Err("cannot segment empty text".to_string());
    }
    let arabic: BTreeSet<&str> = arabic_glyphs().into_iter().collect();
    let german_ext_chars: BTreeSet<String> = german_ext().into_iter().map(|(c, _)| c).collect();
    let script_of = |ch: char| -> &'static str {
        let s = ch.to_string();
        if arabic.contains(s.as_str()) {
            "arabic"
        } else if german_ext_chars.contains(&s) {
            "german"
        } else if ch.is_ascii_digit() {
            // Python: ch.isdigit() and ch in _DIGITS.
            "digits"
        } else if PUNCT.iter().any(|(c, _)| *c == s) {
            "punctuation"
        } else {
            "latin"
        }
    };
    let mut runs: Vec<Segment> = Vec::new();
    for ch in text.chars() {
        let s = script_of(ch);
        if let Some(last) = runs.last_mut() {
            if last.script == s {
                last.text.push(ch);
                continue;
            }
        }
        runs.push(Segment::new(s, &ch.to_string()));
    }
    Ok(runs)
}

/// Composed segment cells with their (width, height) in pixels.
type SegmentCells = (Vec<((i64, i64), CellInfo)>, i64, i64);

fn compose_segment(
    seg: &Segment,
    index: usize,
    scale_x: i64,
    scale_y: i64,
    char_spacing: i64,
) -> Result<SegmentCells, String> {
    let script = get_script(&seg.script)?;
    if seg.text.is_empty() {
        return Err(format!("segment {index} ({}) is empty", seg.script));
    }
    let chars: Vec<String> = seg.text.chars().map(|c| c.to_string()).collect();
    let mut rows_list: Vec<Vec<String>> = Vec::new();
    for ch in &chars {
        rows_list.push(glyph_rows_axes(ch, Some(&seg.script))?);
    }
    let height_px = rows_list.iter().map(|r| r.len() as i64).max().unwrap_or(0);
    let widths: Vec<i64> = rows_list
        .iter()
        .map(|r| r.first().map_or(0, |row| row.chars().count() as i64))
        .collect();
    let width_px: i64 = widths
        .iter()
        .try_fold(0i64, |acc, w| acc.checked_add(*w))
        .and_then(|sum| {
            char_spacing
                .checked_mul(chars.len() as i64 - 1)
                .and_then(|spacing| sum.checked_add(spacing))
        })
        .ok_or_else(|| "segment width overflow".to_string())?;
    // Bound the scaled segment before expanding any pixels, so
    // an absurd scale is a clean error, not a giant allocation.
    let scaled_w = width_px
        .checked_mul(scale_x)
        .ok_or_else(|| "segment width overflow".to_string())?;
    let scaled_h = height_px
        .checked_mul(scale_y)
        .ok_or_else(|| "segment height overflow".to_string())?;
    if scaled_w > MAX_GRID_DIM
        || scaled_h > MAX_GRID_DIM
        || scaled_w
            .checked_mul(scaled_h)
            .is_none_or(|cells| cells > MAX_GRID_CELLS)
    {
        return Err(format!(
            "segment {index} scaled size {scaled_w}x{scaled_h} is too large"
        ));
    }
    let mut order: Vec<usize> = (0..chars.len()).collect();
    if script.rtl {
        order.reverse(); // first character at the right; no mirroring
    }
    let mut cells: Vec<((i64, i64), CellInfo)> = Vec::new();
    let mut x_px: i64 = 0;
    for idx in order {
        let rows = &rows_list[idx];
        let y_off = height_px - rows.len() as i64; // bottom-aligned
        for (gy, row) in rows.iter().enumerate() {
            for (gx, ink) in row.chars().enumerate() {
                if ink == '.' {
                    continue;
                }
                for dy in 0..scale_y {
                    for dx in 0..scale_x {
                        let key = (
                            (x_px + gx as i64) * scale_x + dx,
                            (y_off + gy as i64) * scale_y + dy,
                        );
                        let info = CellInfo {
                            ink,
                            segment: index,
                            script: seg.script.clone(),
                            char: chars[idx].clone(),
                        };
                        if let Some(entry) = cells.iter_mut().find(|(k, _)| *k == key) {
                            entry.1 = info;
                        } else {
                            cells.push((key, info));
                        }
                    }
                }
            }
        }
        x_px += widths[idx] + char_spacing;
    }
    Ok((cells, scaled_w, scaled_h))
}

/// Compose segments into ink cells at non-uniform scale.
/// `layout="row"`: blocks side by side, bottom-aligned;
/// `"column"`: stacked top to bottom, left-aligned. Arabic
/// segments are laid out right-to-left internally.
pub fn compose_segments(
    segments: &SpecSegments,
    scale_x: i64,
    scale_y: i64,
    layout: &str,
    char_spacing: i64,
    segment_gap_cells: i64,
) -> Result<Composed, String> {
    if scale_x < 1 || scale_y < 1 {
        return Err("scale_x and scale_y must be >= 1".to_string());
    }
    if scale_x > MAX_GRID_DIM || scale_y > MAX_GRID_DIM {
        return Err(format!("scale_x and scale_y must be <= {MAX_GRID_DIM}"));
    }
    if char_spacing < 0 || segment_gap_cells < 0 {
        return Err("spacings must be >= 0".to_string());
    }
    if char_spacing > MAX_GRID_DIM || segment_gap_cells > MAX_GRID_DIM {
        return Err(format!("spacings must be <= {MAX_GRID_DIM}"));
    }
    if layout != "row" && layout != "column" {
        return Err(format!(
            "unknown layout {} (row|column)",
            engine_core::py_repr_str(layout)
        ));
    }
    let segs = coerce_segments(segments)?;
    let mut blocks = Vec::new();
    let mut total_cells: usize = 0;
    for (i, seg) in segs.iter().enumerate() {
        let block = compose_segment(seg, i, scale_x, scale_y, char_spacing)?;
        total_cells += block.0.len();
        if total_cells as i64 > MAX_GRID_CELLS {
            return Err("composed content is too large".to_string());
        }
        blocks.push(block);
    }
    let checked_total = |dims: &[i64]| -> Result<i64, String> {
        dims.iter()
            .try_fold(0i64, |acc, d| acc.checked_add(*d))
            .and_then(|sum| {
                segment_gap_cells
                    .checked_mul(blocks.len() as i64 - 1)
                    .and_then(|gaps| sum.checked_add(gaps))
            })
            .ok_or_else(|| "composed size overflow".to_string())
    };
    let (width, height, offsets): (i64, i64, Vec<(i64, i64)>) = if layout == "row" {
        let width = checked_total(&blocks.iter().map(|(_, w, _)| *w).collect::<Vec<_>>())?;
        let height: i64 = blocks.iter().map(|(_, _, h)| *h).max().unwrap_or(0);
        let mut offsets = Vec::new();
        let mut x: i64 = 0;
        for (_, w, h) in &blocks {
            offsets.push((x, height - h));
            x += w + segment_gap_cells;
        }
        (width, height, offsets)
    } else {
        let width: i64 = blocks.iter().map(|(_, w, _)| *w).max().unwrap_or(0);
        let height = checked_total(&blocks.iter().map(|(_, _, h)| *h).collect::<Vec<_>>())?;
        let mut offsets = Vec::new();
        let mut y: i64 = 0;
        for (_, _, h) in &blocks {
            offsets.push((0, y));
            y += h + segment_gap_cells;
        }
        (width, height, offsets)
    };
    if width > MAX_GRID_DIM
        || height > MAX_GRID_DIM
        || width
            .checked_mul(height)
            .is_none_or(|cells| cells > MAX_GRID_CELLS)
    {
        return Err(format!("composed size {width}x{height} is too large"));
    }
    let mut cells: Vec<((i64, i64), CellInfo)> = Vec::new();
    let mut bboxes: Vec<BBox> = Vec::new();
    for ((block_cells, w, h), (ox, oy)) in blocks.iter().zip(offsets.iter()) {
        for ((cx, cy), info) in block_cells {
            let key = (ox + cx, oy + cy);
            if let Some(entry) = cells.iter_mut().find(|(k, _)| *k == key) {
                entry.1 = info.clone();
            } else {
                cells.push((key, info.clone()));
            }
        }
        bboxes.push((*ox, *oy, ox + w - 1, oy + h - 1));
    }
    Ok(Composed {
        cells,
        width,
        height,
        segment_bboxes: bboxes,
        segments: segs,
    })
}

/// Compose mixed-language text (auto-segmented by script),
/// Python defaults scale 1/1, row, spacing 1, gap 2.
pub fn compose_text_axes(text: &str) -> Result<Composed, String> {
    compose_segments(
        &SpecSegments::List(vec![SegmentArg::Text(text.to_string())]),
        1,
        1,
        "row",
        1,
        2,
    )
}

// ---------------------------------------------------------------------------
// Drawing-alphabet axis
// ---------------------------------------------------------------------------

/// Plain-grid symbols the generator draws from.
pub const SYMBOL_POOL: [&str; 15] = [
    "+", "_", "=", "#", "@", "~", "*", "-", "/", "%", "&", "?", "!", "$", "^",
];
/// Letter pool.
pub const LETTER_POOL: &str = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";

const PLAIN_ALIASES: [(&str, &str); 5] = [
    ("=", "eq"),
    (",", "comma"),
    (":", "colon"),
    (";", "semi"),
    ("|", "pipe"),
];

/// Internal token.
pub fn internal_token(plain: &str) -> Result<String, String> {
    if is_valid_token(plain) {
        return Ok(plain.to_string());
    }
    for (k, v) in PLAIN_ALIASES {
        if k == plain {
            return Ok(v.to_string());
        }
    }
    Err(format!(
        "symbol {} cannot be an engine token",
        engine_core::py_repr_str(plain)
    ))
}

fn validate_plain_symbol(sym: &str, what: &str) -> Result<(), String> {
    if sym.chars().count() != 1 {
        return Err(format!(
            "{what} {} is not one character",
            engine_core::py_repr_str(sym)
        ));
    }
    if sym == "." {
        return Err(format!(
            "{what} '.' is the empty-cell marker, cannot be a drawing symbol"
        ));
    }
    if sym.chars().next().is_some_and(|c| c.is_whitespace()) {
        return Err(format!(
            "{what} {} is whitespace",
            engine_core::py_repr_str(sym)
        ));
    }
    internal_token(sym)?;
    Ok(())
}

/// Drawing alphabet: which plain characters filled cells use.
/// See `engine/axes.py` Alphabet docstring for the kinds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Alphabet {
    /// Kind tag.
    pub kind: String,
    /// Symbols.
    pub symbols: Vec<String>,
    /// Pattern tag.
    pub pattern: String,
    /// Letter.
    pub letter: String,
}

impl Alphabet {
    /// Checked constructor; `Err` mirrors Python raising `ValueError`.
    pub fn try_new(
        kind: &str,
        symbols: Vec<String>,
        pattern: &str,
        letter: &str,
    ) -> Result<Alphabet, String> {
        match kind {
            "one_symbol" => {
                if symbols.len() != 1 {
                    return Err("one_symbol needs exactly one symbol".to_string());
                }
            }
            "two_symbol" => {
                if symbols.len() != 2 {
                    return Err("two_symbol needs exactly two symbols".to_string());
                }
                if !["body_dot", "checker", "fg_bg"].contains(&pattern) {
                    return Err(format!(
                        "two_symbol pattern {} (body_dot|checker|fg_bg)",
                        engine_core::py_repr_str(pattern)
                    ));
                }
            }
            "symbol_letter" => {
                if symbols.len() != 1 {
                    return Err("symbol_letter needs exactly one symbol".to_string());
                }
                if !["parity", "row", "column", "sequential"].contains(&pattern) {
                    return Err(format!(
                        "symbol_letter rule {} (parity|row|column|sequential)",
                        engine_core::py_repr_str(pattern)
                    ));
                }
                validate_plain_symbol(letter, "letter")?;
                if !letter.chars().all(|c| c.is_alphabetic()) {
                    return Err(format!(
                        "symbol_letter letter {} is not a letter",
                        engine_core::py_repr_str(letter)
                    ));
                }
            }
            other => {
                return Err(format!(
                    "unknown alphabet kind {}",
                    engine_core::py_repr_str(other)
                ))
            }
        }
        for sym in &symbols {
            validate_plain_symbol(sym, "symbol")?;
        }
        let distinct: BTreeSet<&String> = symbols.iter().collect();
        if distinct.len() != symbols.len() {
            return Err(format!(
                "alphabet symbols ({}) not distinct",
                symbols
                    .iter()
                    .map(|s| engine_core::py_repr_str(s))
                    .collect::<Vec<_>>()
                    .join(", ")
                    + if symbols.len() == 1 { "," } else { "" }
            ));
        }
        if !letter.is_empty() && symbols.iter().any(|s| s == letter) {
            return Err("symbol_letter letter equals its symbol".to_string());
        }
        Ok(Alphabet {
            kind: kind.to_string(),
            symbols,
            pattern: pattern.to_string(),
            letter: letter.to_string(),
        })
    }

    /// Plain characters used for FILLED cells.
    pub fn plain_chars(&self) -> Vec<String> {
        // Guards keep a directly-constructed malformed alphabet
        // (bypassing `try_new`) from panicking here; task
        // building re-validates and rejects it cleanly.
        if self.kind == "symbol_letter" {
            let mut out: Vec<String> = self.symbols.first().cloned().into_iter().collect();
            out.push(self.letter.clone());
            return out;
        }
        if self.kind == "two_symbol" && self.pattern == "fg_bg" {
            return self.symbols.first().cloned().into_iter().collect();
        }
        self.symbols.clone()
    }

    /// Empty-cell character.
    pub fn empty_char(&self) -> String {
        if self.kind == "two_symbol" && self.pattern == "fg_bg" {
            self.symbols
                .get(1)
                .cloned()
                .unwrap_or_else(|| ".".to_string())
        } else {
            ".".to_string()
        }
    }

    /// Plain character for a filled content cell at (x, y);
    /// `seq` is its row-major index among filled content cells.
    pub fn symbol_for(&self, x: i64, y: i64, ink: char, seq: usize) -> String {
        let first = || {
            self.symbols
                .first()
                .cloned()
                .unwrap_or_else(|| ".".to_string())
        };
        if self.kind == "one_symbol" {
            return first();
        }
        if self.kind == "two_symbol" {
            return match self.pattern.as_str() {
                "body_dot" => {
                    if ink == '#' {
                        first()
                    } else {
                        self.symbols.get(1).cloned().unwrap_or_else(first)
                    }
                }
                "checker" => self
                    .symbols
                    .get((x.wrapping_add(y)).rem_euclid(2) as usize)
                    .cloned()
                    .unwrap_or_else(first),
                _ => first(),
            };
        }
        let use_symbol = match self.pattern.as_str() {
            "parity" => (x.wrapping_add(y)).rem_euclid(2) == 0,
            "row" => y.rem_euclid(2) == 0,
            "column" => x.rem_euclid(2) == 0,
            _ => seq.is_multiple_of(2),
        };
        if use_symbol {
            first()
        } else {
            self.letter.clone()
        }
    }

    /// Canonical description text.
    pub fn describe(&self) -> String {
        let repr = engine_core::py_repr_str;
        let sym = |i: usize| self.symbols.get(i).map_or("?", String::as_str);
        if self.kind == "one_symbol" {
            return format!("only the symbol {} for every filled cell", repr(sym(0)));
        }
        if self.kind == "two_symbol" {
            let (a, b) = (sym(0), sym(1));
            return match self.pattern.as_str() {
                "body_dot" => format!(
                    "the symbol {} for body cells and {} for dot cells \
                     (umlaut/Arabic dots and punctuation dots)",
                    repr(a),
                    repr(b)
                ),
                "checker" => format!(
                    "filled cells alternate {} where x+y is even and {} \
                     where x+y is odd",
                    repr(a),
                    repr(b)
                ),
                _ => format!(
                    "the symbol {} for filled cells and {} for empty \
                     cells (no '.' anywhere)",
                    repr(a),
                    repr(b)
                ),
            };
        }
        let (s, letter) = (sym(0), self.letter.as_str());
        let rule = match self.pattern.as_str() {
            "parity" => format!("{} where x+y is even, {} where odd", repr(s), repr(letter)),
            "row" => format!("{} on even rows, {} on odd rows", repr(s), repr(letter)),
            "column" => format!(
                "{} on even columns, {} on odd columns",
                repr(s),
                repr(letter)
            ),
            _ => format!(
                "alternating {}, {}, {}, ... in row-major order over \
                 the answer's filled cells (relation symbols excluded)",
                repr(s),
                repr(letter),
                repr(s)
            ),
        };
        format!("filled cells alternate symbol and letter: {rule}")
    }
}

/// Checked variant of `one_symbol`; `Err` mirrors Python raising `ValueError`.
pub fn try_one_symbol(symbol: &str) -> Result<Alphabet, String> {
    Alphabet::try_new("one_symbol", vec![symbol.to_string()], "", "")
}
/// One symbol.
pub fn one_symbol(symbol: &str) -> Alphabet {
    try_one_symbol(symbol).unwrap_or_else(|e| panic!("{e}"))
}
/// Checked variant of `two_symbol`; `Err` mirrors Python raising `ValueError`.
pub fn try_two_symbol(first: &str, second: &str, pattern: &str) -> Result<Alphabet, String> {
    Alphabet::try_new(
        "two_symbol",
        vec![first.to_string(), second.to_string()],
        pattern,
        "",
    )
}
/// Two symbol.
pub fn two_symbol(first: &str, second: &str, pattern: &str) -> Alphabet {
    try_two_symbol(first, second, pattern).unwrap_or_else(|e| panic!("{e}"))
}
/// Checked variant of `symbol_letter`; `Err` mirrors Python raising `ValueError`.
pub fn try_symbol_letter(symbol: &str, letter: &str, rule: &str) -> Result<Alphabet, String> {
    Alphabet::try_new("symbol_letter", vec![symbol.to_string()], rule, letter)
}
/// Symbol letter.
pub fn symbol_letter(symbol: &str, letter: &str, rule: &str) -> Alphabet {
    try_symbol_letter(symbol, letter, rule).unwrap_or_else(|e| panic!("{e}"))
}

// ---------------------------------------------------------------------------
// Meeting / adjacency relation axis
// ---------------------------------------------------------------------------

fn cell_at(rows: &[String], x: i64, y: i64) -> Option<String> {
    if y >= 0 && (y as usize) < rows.len() {
        let row: Vec<char> = rows[y as usize].chars().collect();
        if x >= 0 && (x as usize) < row.len() {
            return Some(row[x as usize].to_string());
        }
    }
    None
}

fn cell_is(rows: &[String], x: i64, y: i64, value: &str) -> bool {
    cell_at(rows, x, y).as_deref() == Some(value)
}

/// Answer between two symbols that touch it.
pub fn check_between_columns(rows: &[String], bbox: BBox, left: &str, right: &str) -> bool {
    let (x0, y0, x1, y1) = bbox;
    let width = if rows.is_empty() {
        0
    } else {
        rows[0].chars().count() as i64
    };
    if x0 < 1 || x1.saturating_add(1) >= width {
        return false;
    }
    (y0..=y1).all(|y| cell_is(rows, x0 - 1, y, left))
        && (y0..=y1).all(|y| cell_is(rows, x1 + 1, y, right))
}

/// Row analogue of [`check_between_columns`].
pub fn check_between_rows(rows: &[String], bbox: BBox, top: &str, bottom: &str) -> bool {
    let (x0, y0, x1, y1) = bbox;
    if y0 < 1 || y1.saturating_add(1) >= rows.len() as i64 {
        return false;
    }
    (x0..=x1).all(|x| cell_is(rows, x, y0 - 1, top))
        && (x0..=x1).all(|x| cell_is(rows, x, y1 + 1, bottom))
}

/// Some `letter` cell edge-adjacent to some `symbol` cell.
pub fn check_letter_beside_symbol(rows: &[String], letter: &str, symbol: &str) -> bool {
    for (y, row) in rows.iter().enumerate() {
        for (x, ch) in row.chars().enumerate() {
            if ch.to_string() != letter {
                continue;
            }
            for (dx, dy) in [(1, 0), (-1, 0), (0, 1), (0, -1)] {
                if cell_is(rows, x as i64 + dx, y as i64 + dy, symbol) {
                    return true;
                }
            }
        }
    }
    false
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// Parts touching detail record (see the module documentation).
pub struct PartsTouchingDetail {
    /// Whether the bounding boxes are adjacent.
    pub bbox_adjacent: bool,
    /// Whether the ink is adjacent.
    pub ink_adjacent: bool,
}

impl PartsTouchingDetail {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        format!(
            "{{\"bbox_adjacent\": {}, \"ink_adjacent\": {}}}",
            self.bbox_adjacent, self.ink_adjacent
        )
    }
}

/// Part A touching part B, two readings: bbox edge-adjacency
/// and ink edge-adjacency.
pub fn parts_touching_detail(
    rows: &[String],
    bbox_a: BBox,
    bbox_b: BBox,
    empty: &str,
) -> PartsTouchingDetail {
    let (ax0, ay0, ax1, ay1) = bbox_a;
    let (bx0, by0, bx1, by1) = bbox_b;
    let y_overlap = ay0 <= by1 && by0 <= ay1;
    let x_overlap = ax0 <= bx1 && bx0 <= ax1;
    let bbox_adjacent = ((ax1.saturating_add(1) == bx0 || bx1.saturating_add(1) == ax0)
        && y_overlap)
        || ((ay1.saturating_add(1) == by0 || by1.saturating_add(1) == ay0) && x_overlap);
    // Clamp the ink scans to the actual grid: a malformed
    // bbox spanning absurd ranges must not loop over them.
    let grid_w = rows
        .iter()
        .map(|r| r.chars().count() as i64)
        .max()
        .unwrap_or(0);
    let grid_h = rows.len() as i64;
    let clamp = |lo: i64, hi: i64, limit: i64| (lo.max(0), hi.min(limit - 1));
    let (bx_lo, bx_hi) = clamp(bx0, bx1, grid_w);
    let (by_lo, by_hi) = clamp(by0, by1, grid_h);
    let (ax_lo, ax_hi) = clamp(ax0, ax1, grid_w);
    let (ay_lo, ay_hi) = clamp(ay0, ay1, grid_h);
    let mut ink_b: HashSet<(i64, i64)> = HashSet::new();
    for y in by_lo..=by_hi {
        for x in bx_lo..=bx_hi {
            if let Some(c) = cell_at(rows, x, y) {
                if c != empty {
                    ink_b.insert((x, y));
                }
            }
        }
    }
    let mut ink_adjacent = false;
    for y in ay_lo..=ay_hi {
        for x in ax_lo..=ax_hi {
            match cell_at(rows, x, y) {
                None => continue,
                Some(c) if c == empty => continue,
                _ => {}
            }
            if [(1, 0), (-1, 0), (0, 1), (0, -1)]
                .iter()
                .any(|(dx, dy)| ink_b.contains(&(x + dx, y + dy)))
            {
                ink_adjacent = true;
            }
        }
    }
    PartsTouchingDetail {
        bbox_adjacent,
        ink_adjacent,
    }
}

/// Check the parts touching.
pub fn check_parts_touching(rows: &[String], bbox_a: BBox, bbox_b: BBox, empty: &str) -> bool {
    let detail = parts_touching_detail(rows, bbox_a, bbox_b, empty);
    detail.bbox_adjacent || detail.ink_adjacent
}

/// The border of `frame_bbox` is all `frame_symbol` and (if
/// given) `inner_bbox` lies strictly inside it.
pub fn check_frame_rectangle(
    rows: &[String],
    frame_bbox: BBox,
    frame_symbol: &str,
    inner_bbox: Option<BBox>,
) -> bool {
    let (fx0, fy0, fx1, fy1) = frame_bbox;
    let width = if rows.is_empty() {
        0
    } else {
        rows[0].chars().count() as i64
    };
    if fx0 < 0 || fy0 < 0 || fy1 >= rows.len() as i64 || fx1 >= width {
        return false;
    }
    let border_ok = (fx0..=fx1).all(|x| cell_is(rows, x, fy0, frame_symbol))
        && (fx0..=fx1).all(|x| cell_is(rows, x, fy1, frame_symbol))
        && (fy0..=fy1).all(|y| cell_is(rows, fx0, y, frame_symbol))
        && (fy0..=fy1).all(|y| cell_is(rows, fx1, y, frame_symbol));
    if !border_ok {
        return false;
    }
    if let Some((ix0, iy0, ix1, iy1)) = inner_bbox {
        return fx0 < ix0 && ix1 < fx1 && fy0 < iy0 && iy1 < fy1;
    }
    true
}

/// A `frame_symbol` rectangle surrounds `bbox` with `gap`
/// empty cells between bbox and frame.
pub fn check_inside_frame(rows: &[String], bbox: BBox, frame_symbol: &str, gap: i64) -> bool {
    let (x0, y0, x1, y1) = bbox;
    let frame = (
        x0.saturating_sub(gap).saturating_sub(1),
        y0.saturating_sub(gap).saturating_sub(1),
        x1.saturating_add(gap).saturating_add(1),
        y1.saturating_add(gap).saturating_add(1),
    );
    check_frame_rectangle(rows, frame, frame_symbol, Some(bbox))
}

/// Context a relation checker needs (Python dict).
#[derive(Clone, Debug, PartialEq)]
pub struct RelationContext {
    /// Answer bounding box (inclusive).
    pub answer_bbox: BBox,
    /// Segment bounding boxes (inclusive).
    pub segment_bboxes: Vec<BBox>,
    /// Frame bounding box (inclusive).
    pub frame_bbox: Option<BBox>,
    /// Empty-cell character.
    pub empty_char: String,
}

/// One meeting/adjacency constraint.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Relation {
    /// Kind tag.
    pub kind: String,
    /// First element.
    pub first: String,
    /// Second element.
    pub second: String,
    /// Gap in cells.
    pub gap: i64,
    /// First part.
    pub part_a: i64,
    /// Second part.
    pub part_b: i64,
}

impl Relation {
    /// Checked constructor; `Err` mirrors Python raising `ValueError`.
    pub fn try_new(
        kind: &str,
        first: &str,
        second: &str,
        gap: i64,
        part_a: i64,
        part_b: i64,
    ) -> Result<Relation, String> {
        match kind {
            "between_columns" | "between_rows" | "letter_beside_symbol" => {
                validate_plain_symbol(first, "relation symbol")?;
                validate_plain_symbol(second, "relation symbol")?;
                if first == second {
                    return Err(format!("{kind}: the two symbols must differ"));
                }
                if kind == "letter_beside_symbol" && !first.chars().all(|c| c.is_alphabetic()) {
                    return Err("letter_beside_symbol: first must be a letter".to_string());
                }
            }
            "inside_frame" => {
                validate_plain_symbol(first, "frame symbol")?;
                if gap < 0 {
                    return Err("inside_frame gap must be >= 0".to_string());
                }
            }
            "parts_touching" => {
                if part_a == part_b || part_a < 0 || part_b < 0 {
                    return Err("parts_touching needs two distinct segment indices".to_string());
                }
            }
            other => {
                return Err(format!(
                    "unknown relation kind {}",
                    engine_core::py_repr_str(other)
                ))
            }
        }
        Ok(Relation {
            kind: kind.to_string(),
            first: first.to_string(),
            second: second.to_string(),
            gap,
            part_a,
            part_b,
        })
    }

    /// Decoration symbols.
    pub fn decoration_symbols(&self) -> Vec<String> {
        match self.kind.as_str() {
            "between_columns" | "between_rows" | "letter_beside_symbol" => {
                vec![self.first.clone(), self.second.clone()]
            }
            "inside_frame" => vec![self.first.clone()],
            _ => Vec::new(),
        }
    }

    /// Machine-check this relation on a plain grid.
    pub fn check(&self, rows: &[String], context: &RelationContext) -> bool {
        let bbox = context.answer_bbox;
        match self.kind.as_str() {
            "between_columns" => check_between_columns(rows, bbox, &self.first, &self.second),
            "between_rows" => check_between_rows(rows, bbox, &self.first, &self.second),
            "letter_beside_symbol" => check_letter_beside_symbol(rows, &self.first, &self.second),
            "parts_touching" => {
                let bbox_of = |part: i64| {
                    usize::try_from(part)
                        .ok()
                        .and_then(|i| context.segment_bboxes.get(i).copied())
                };
                match (bbox_of(self.part_a), bbox_of(self.part_b)) {
                    (Some(a), Some(b)) => check_parts_touching(rows, a, b, &context.empty_char),
                    _ => false,
                }
            }
            "inside_frame" => {
                if let Some(frame_bbox) = context.frame_bbox {
                    check_frame_rectangle(rows, frame_bbox, &self.first, Some(bbox))
                } else {
                    check_inside_frame(rows, bbox, &self.first, self.gap)
                }
            }
            // Unknown kind (directly-constructed malformed
            // relation): unsatisfied, never silently a frame.
            _ => false,
        }
    }
}

/// Checked variant of `between_columns`; `Err` mirrors Python raising `ValueError`.
pub fn try_between_columns(left: &str, right: &str) -> Result<Relation, String> {
    Relation::try_new("between_columns", left, right, 1, 0, 1)
}
/// Between columns.
pub fn between_columns(left: &str, right: &str) -> Relation {
    try_between_columns(left, right).unwrap_or_else(|e| panic!("{e}"))
}
/// Checked variant of `between_rows`; `Err` mirrors Python raising `ValueError`.
pub fn try_between_rows(top: &str, bottom: &str) -> Result<Relation, String> {
    Relation::try_new("between_rows", top, bottom, 1, 0, 1)
}
/// Between rows.
pub fn between_rows(top: &str, bottom: &str) -> Relation {
    try_between_rows(top, bottom).unwrap_or_else(|e| panic!("{e}"))
}
/// Checked variant of `letter_beside_symbol`; `Err` mirrors Python raising `ValueError`.
pub fn try_letter_beside_symbol(letter: &str, symbol: &str) -> Result<Relation, String> {
    Relation::try_new("letter_beside_symbol", letter, symbol, 1, 0, 1)
}
/// Letter beside symbol.
pub fn letter_beside_symbol(letter: &str, symbol: &str) -> Relation {
    try_letter_beside_symbol(letter, symbol).unwrap_or_else(|e| panic!("{e}"))
}
/// Checked variant of `parts_touching`; `Err` mirrors Python raising `ValueError`.
pub fn try_parts_touching(part_a: i64, part_b: i64) -> Result<Relation, String> {
    Relation::try_new("parts_touching", "", "", 1, part_a, part_b)
}
/// Parts touching.
pub fn parts_touching(part_a: i64, part_b: i64) -> Relation {
    try_parts_touching(part_a, part_b).unwrap_or_else(|e| panic!("{e}"))
}
/// Checked variant of `inside_frame`; `Err` mirrors Python raising `ValueError`.
pub fn try_inside_frame(frame_symbol: &str, gap: i64) -> Result<Relation, String> {
    Relation::try_new("inside_frame", frame_symbol, "", gap, 0, 1)
}
/// Inside frame.
pub fn inside_frame(frame_symbol: &str, gap: i64) -> Relation {
    try_inside_frame(frame_symbol, gap).unwrap_or_else(|e| panic!("{e}"))
}

// ---------------------------------------------------------------------------
// Task construction
// ---------------------------------------------------------------------------

/// One point in the axis product. `width`/`height` force an
/// exact grid size (raise if content+relations do not fit --
/// never clip); None sizes the grid to content plus `padding`.
#[derive(Clone, Debug, PartialEq)]
pub struct AxesSpec {
    /// Text segments.
    pub segments: SpecSegments,
    /// Alphabet.
    pub alphabet: Alphabet,
    /// Horizontal scale factor.
    pub scale_x: i64,
    /// Vertical scale factor.
    pub scale_y: i64,
    /// Layout tag.
    pub layout: String,
    /// Spatial relations.
    pub relations: Vec<Relation>,
    /// Grid width in cells.
    pub width: Option<i64>,
    /// Grid height in cells.
    pub height: Option<i64>,
    /// Padding in cells.
    pub padding: i64,
    /// Colour name.
    pub color: String,
    /// Character spacing in pixels.
    pub char_spacing: i64,
    /// None: 2, or 0 if touching.
    pub segment_gap_cells: Option<i64>,
    /// Whether the filled-cell count is stated publicly in the prompt.
    pub public_count: bool,
}

impl AxesSpec {
    /// Python defaults: scale 1/1, row, no relations, no forced
    /// size, padding 2, red, char_spacing 1, gap None,
    /// public_count true.
    pub fn new(segments: SpecSegments, alphabet: Alphabet) -> AxesSpec {
        AxesSpec {
            segments,
            alphabet,
            scale_x: 1,
            scale_y: 1,
            layout: "row".to_string(),
            relations: Vec::new(),
            width: None,
            height: None,
            padding: 2,
            color: "red".to_string(),
            char_spacing: 1,
            segment_gap_cells: None,
            public_count: true,
        }
    }
}

/// Engine-private constraints pinning the ideal exactly (axes
/// version: exclusion cover + exact total + exact count per
/// symbol + position pinning of every NON-majority symbol).
fn private_rules(ideal: &Drawing, color: &str) -> Vec<Rule> {
    let filled: HashSet<(i64, i64)> = ideal
        .filled_cells()
        .iter()
        .map(|b| (b.x as i64, b.y as i64))
        .collect();
    let mut comp: Vec<Vec<(i64, i64)>> = Vec::new();
    for x in 0..ideal.width as i64 {
        let mut intervals: Vec<(i64, i64)> = Vec::new();
        for y in 0..ideal.height as i64 {
            if filled.contains(&(x, y)) {
                continue;
            }
            if let Some(last) = intervals.last_mut() {
                if y == last.1 + 1 {
                    last.1 = y;
                    continue;
                }
            }
            intervals.push((y, y));
        }
        comp.push(intervals);
    }
    let mut rules: Vec<Rule> = Vec::new();
    let mut x: i64 = 0;
    while x < ideal.width as i64 {
        let mut x1 = x;
        while x1 + 1 < ideal.width as i64 && comp[(x1 + 1) as usize] == comp[x as usize] {
            x1 += 1;
        }
        for &(y0, y1) in &comp[x as usize] {
            rules.push(Rule::from_pairs(
                "exclusion",
                &[
                    ("x0", &x.to_string()),
                    ("y0", &y0.to_string()),
                    ("x1", &x1.to_string()),
                    ("y1", &y1.to_string()),
                ],
            ));
        }
        x = x1 + 1;
    }
    rules.push(Rule::from_pairs(
        "equal_division",
        &[
            ("target", "color"),
            ("values", color),
            ("each", &ideal.n_filled().to_string()),
        ],
    ));
    let used = ideal.symbols_used();
    for sym in &used {
        rules.push(Rule::from_pairs(
            "count",
            &[
                ("target", "symbol"),
                ("value", sym),
                ("n", &ideal.count_by_symbol(sym).to_string()),
                ("op", "=="),
            ],
        ));
    }
    if used.len() > 1 {
        // Python max(used, key=count_by_symbol): first max wins.
        let mut majority = used[0].clone();
        for sym in &used[1..] {
            if ideal.count_by_symbol(sym) > ideal.count_by_symbol(&majority) {
                majority = sym.clone();
            }
        }
        for b in ideal.filled_cells() {
            if b.symbol != majority {
                rules.push(Rule::from_pairs(
                    "position",
                    &[
                        ("x", &b.x.to_string()),
                        ("y", &b.y.to_string()),
                        ("color", &b.color.clone()),
                        ("symbol", &b.symbol.clone()),
                    ],
                ));
            }
        }
    }
    rules
}

/// Render a float for JSON: finite values keep their exact
/// `Display` form; non-finite values (corrupt fields) become
/// `null`, never a bare `NaN`/`inf` token (2026-12-20 audit).
fn json_f64(x: f64) -> String {
    if x.is_finite() {
        format!("{x}")
    } else {
        "null".to_string()
    }
}

#[derive(Clone, Debug, PartialEq)]
/// Axes diagnostics record (see the module documentation).
pub struct AxesDiagnostics {
    /// Content score in [0, 1].
    pub content_score: f64,
    /// Segment scores.
    pub segment_scores: Vec<f64>,
    /// Script names.
    pub scripts: Vec<String>,
    /// Alphabet symbol accuracy.
    pub alphabet_symbol_accuracy: f64,
    /// Horizontal scale factor.
    pub scale_x: i64,
    /// Vertical scale factor.
    pub scale_y: i64,
    /// Layout tag.
    pub layout: String,
    /// Answer ink bounding box (inclusive).
    pub answer_ink_bbox: Option<BBox>,
    /// Ideal ink bounding box (inclusive).
    pub ideal_ink_bbox: BBox,
    /// Whether the ink bounding box is exact.
    pub ink_bbox_exact: bool,
    /// Spatial relations.
    pub relations: Vec<(String, bool)>,
    /// Whether all relations are satisfied.
    pub all_relations_satisfied: bool,
}

impl AxesDiagnostics {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let bbox = |b: BBox| format!("[{}, {}, {}, {}]", b.0, b.1, b.2, b.3);
        let seg_scores: Vec<String> = self.segment_scores.iter().map(|s| json_f64(*s)).collect();
        let scripts: Vec<String> = self
            .scripts
            .iter()
            .map(|s| engine_core::json_str(s))
            .collect();
        let relations: Vec<String> = self
            .relations
            .iter()
            .map(|(kind, ok)| {
                format!(
                    "{{\"kind\": {}, \"satisfied\": {}}}",
                    engine_core::json_str(kind),
                    ok
                )
            })
            .collect();
        format!(
            "{{\"content_score\": {}, \"segment_scores\": [{}], \
             \"scripts\": [{}], \"alphabet_symbol_accuracy\": {}, \
             \"scale_x\": {}, \"scale_y\": {}, \"layout\": {}, \
             \"answer_ink_bbox\": {}, \"ideal_ink_bbox\": {}, \
             \"ink_bbox_exact\": {}, \"relations\": [{}], \
             \"all_relations_satisfied\": {}}}",
            json_f64(self.content_score),
            seg_scores.join(", "),
            scripts.join(", "),
            json_f64(self.alphabet_symbol_accuracy),
            self.scale_x,
            self.scale_y,
            engine_core::json_str(&self.layout),
            match self.answer_ink_bbox {
                Some(b) => bbox(b),
                None => "null".to_string(),
            },
            bbox(self.ideal_ink_bbox),
            self.ink_bbox_exact,
            relations.join(", "),
            self.all_relations_satisfied
        )
    }
}

#[derive(Clone, Debug, PartialEq)]
/// Axes result record (see the module documentation).
pub struct AxesResult {
    /// WRITE verification result.
    pub write: WriteResult,
    /// Per-relation results.
    pub relation_results: Vec<bool>,
    /// Diagnostics record.
    pub diagnostics: AxesDiagnostics,
    /// Form issues found in the answer.
    pub form_issues: Vec<String>,
}

impl AxesResult {
    /// Binary verdict.
    pub fn verdict(&self) -> f64 {
        self.write.verdict
    }
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let relations: Vec<String> = self
            .relation_results
            .iter()
            .map(|b| b.to_string())
            .collect();
        let issues: Vec<String> = self
            .form_issues
            .iter()
            .map(|s| engine_core::json_str(s))
            .collect();
        format!(
            "{{\"verdict\": {}, \"relation_results\": [{}], \
             \"diagnostics\": {}, \"form_issues\": [{}], \"write\": {}}}",
            json_f64(self.verdict()),
            relations.join(", "),
            self.diagnostics.to_json(),
            issues.join(", "),
            self.write.to_json()
        )
    }
}

#[derive(Clone, Debug, PartialEq)]
/// Axes task record (see the module documentation).
pub struct AxesTask {
    /// The underlying task.
    pub task: Task,
    /// Specification record.
    pub spec: AxesSpec,
    /// Text segments.
    pub segments: Vec<Segment>,
    /// Answer bounding box (inclusive).
    pub answer_bbox: BBox,
    /// Segment bounding boxes (inclusive).
    pub segment_bboxes: Vec<BBox>,
    /// Frame bounding box (inclusive).
    pub frame_bbox: Option<BBox>,
    /// Ideal rows in plain format.
    pub plain_ideal_rows: Vec<String>,
    /// Content positions.
    pub content_positions: BTreeSet<(i64, i64)>,
    /// Decoration cells in Python dict order.
    pub decoration_cells: Vec<((i64, i64), String)>,
    /// Plain -> internal token, Python dict order.
    pub internal_by_plain: Vec<(String, String)>,
    /// Plain token by internal token.
    pub plain_by_internal: Vec<(String, String)>,
}

impl AxesTask {
    /// Prompt text sent to the model.
    pub fn prompt(&self) -> &str {
        &self.task.prompt
    }
    /// Ideal (reference) drawing.
    pub fn ideal(&self) -> &Drawing {
        &self.task.ideal
    }
    /// Alphabet.
    pub fn alphabet(&self) -> &Alphabet {
        &self.spec.alphabet
    }
    /// Relations.
    pub fn relations(&self) -> &[Relation] {
        &self.spec.relations
    }
    /// Relation context record.
    pub fn relation_context(&self) -> RelationContext {
        RelationContext {
            answer_bbox: self.answer_bbox,
            segment_bboxes: self.segment_bboxes.clone(),
            frame_bbox: self.frame_bbox,
            empty_char: self.alphabet().empty_char(),
        }
    }
    /// Check the spatial relations.
    pub fn check_relations(&self, rows: &[String]) -> Vec<bool> {
        let ctx = self.relation_context();
        self.relations()
            .iter()
            .map(|rel| rel.check(rows, &ctx))
            .collect()
    }
    /// Plain-format rows of a drawing.
    pub fn plain_rows_of(&self, drawing: &Drawing) -> Vec<String> {
        let empty = self.alphabet().empty_char();
        drawing
            .cells
            .iter()
            .map(|row| {
                row.iter()
                    .map(|cell| match cell {
                        None => empty.clone(),
                        Some(b) => self
                            .plain_by_internal
                            .iter()
                            .find(|(k, _)| *k == b.symbol)
                            .map(|(_, v)| v.clone())
                            .unwrap_or_else(|| b.symbol.clone()),
                    })
                    .collect::<Vec<_>>()
                    .join("")
            })
            .collect()
    }
    /// Verify an answer drawing against this task.
    pub fn verify_axes_drawing(&self, drawing: &Drawing) -> AxesResult {
        let rows = self.plain_rows_of(drawing);
        self.score(drawing, &rows, Vec::new())
    }
    /// Score a plain-grid answer: exactly `height` lines of
    /// `width` characters from the allowed plain alphabet.
    pub fn verify_axes_answer(&self, answer: &str) -> AxesResult {
        let (width, height) = (self.task.width, self.task.height);
        if width == 0 || height == 0 {
            // Drawing::from_cells rejects a zero grid; score an
            // empty drawing through the zero-grid guard in
            // `score` instead of panicking. The 1x1 placeholder
            // only carries the (empty) answer ink.
            let drawing = Drawing::from_cells(1, 1, Vec::new());
            return self.score(&drawing, &[], Vec::new());
        }
        let empty = self.alphabet().empty_char();
        let allowed: BTreeSet<String> = self
            .internal_by_plain
            .iter()
            .map(|(k, _)| k.clone())
            .chain(std::iter::once(empty.clone()))
            .collect();
        let trimmed = answer.trim_matches('\n');
        let lines: Vec<String> = trimmed
            .split('\n')
            .map(|ln| ln.strip_suffix('\n').unwrap_or(ln).to_string())
            .collect();
        let mut issues: Vec<String> = Vec::new();
        if lines.len() != height {
            issues.push(format!(
                "answer has {} lines, expected {height}",
                lines.len()
            ));
        }
        // Sentinel for wholly unknown-symbol cells, mirroring
        // the semantic verifier (semantic-verify-residual-
        // 20261220): the prompt allows only the stated plain
        // characters, so an unknown-symbol cell differs from
        // the ideal whatever the ideal holds there. Dropping
        // it (the old behaviour) hid the content error of
        // extra unknown ink on the background -- the exact
        // ideal plus unknown ink on every background cell
        // matched every cell, with only form issues against
        // it. The cell is kept under a sentinel token distinct
        // from every configured internal token (alphabet and
        // relation decorations alike; the actual character may
        // not be a valid engine token at all -- space, tab,
        // delimiters -- and is preserved in the form issue),
        // in the task colour, so each such cell is exactly one
        // content mismatch plus one form issue, the same
        // accounting as an absent alphabet symbol in `score`.
        // Substitution for ideal ink was already one mismatch
        // and stays exactly one; only extra ink changes, from
        // zero content error to one per cell. Tightening only:
        // no answer's score can improve, and the exact ideal
        // still passes clean.
        let mut unknown_token = "unknown-symbol".to_string();
        while self
            .internal_by_plain
            .iter()
            .any(|(_, token)| *token == unknown_token)
        {
            unknown_token.push('x');
        }
        // A hand-mutated colour or internal token that is not a
        // valid engine token must score as a form issue, never
        // panic inside Block::new. Valid tasks are untouched:
        // their colour and tokens are valid by construction.
        let block_color = if is_valid_token(&self.spec.color) {
            self.spec.color.clone()
        } else {
            issues.push(format!(
                "task colour {} is not a valid token",
                engine_core::py_repr_str(&self.spec.color)
            ));
            "red".to_string()
        };
        let mut blocks: Vec<Block> = Vec::new();
        for (y, line) in lines.iter().take(height).enumerate() {
            let chars: Vec<char> = line.chars().collect();
            if chars.len() != width {
                issues.push(format!(
                    "line {y} has {} cells, expected {width}",
                    chars.len()
                ));
            }
            for (x, ch) in chars.iter().take(width).enumerate() {
                let ch_s = ch.to_string();
                if ch_s == empty {
                    continue;
                }
                let internal = if allowed.contains(&ch_s) {
                    self.internal_by_plain
                        .iter()
                        .find(|(k, _)| *k == ch_s)
                        .map(|(_, v)| v.clone())
                } else {
                    None
                };
                match internal {
                    Some(internal) if is_valid_token(&internal) => {
                        blocks.push(Block::new(x, y, block_color.clone(), internal));
                    }
                    _ => {
                        issues.push(format!(
                            "line {y} cell {x}: symbol {} not allowed",
                            engine_core::py_repr_str(&ch_s)
                        ));
                        blocks.push(Block::new(x, y, block_color.clone(), unknown_token.clone()));
                    }
                }
            }
        }
        let drawing = Drawing::from_cells(width, height, blocks);
        let empty_char = empty.chars().next().unwrap_or('.');
        let rows: Vec<String> = (0..height)
            .map(|y| {
                let mut chars: Vec<char> = if y < lines.len() {
                    lines[y].chars().collect()
                } else {
                    Vec::new()
                };
                while chars.len() < width {
                    chars.push(empty_char);
                }
                chars.truncate(width);
                chars.into_iter().collect()
            })
            .collect();
        self.score(&drawing, &rows, issues)
    }

    fn score(&self, drawing: &Drawing, rows: &[String], issues: Vec<String>) -> AxesResult {
        // Alphabet symbols that never occur among the ideal's
        // filled answer cells are not promised by the prompt
        // (the body/dot case: a configured dot symbol on a
        // no-dot answer, or the body symbol on a dot-only
        // answer; likewise a checker/symbol-letter symbol the
        // prompt names as absent). Using one is a form issue
        // per cell. The cell stays in the measured drawing, so
        // the content mismatch is still counted cell for cell
        // and the verdict can never pass. Mirrors the semantic
        // verifier fix (semantic-verify-dot-fix-20261220).
        let mut issues = issues;
        let plain_of = |internal: &str| -> String {
            self.plain_by_internal
                .iter()
                .find(|(k, _)| k == internal)
                .map(|(_, v)| v.clone())
                .unwrap_or_else(|| internal.to_string())
        };
        let cell_of = |d: &Drawing, x: i64, y: i64| -> Option<Block> {
            if x < 0 || y < 0 {
                return None;
            }
            d.cells.get(y as usize)?.get(x as usize)?.as_ref().cloned()
        };
        let present: BTreeSet<String> = self
            .content_positions
            .iter()
            .filter_map(|&(x, y)| cell_of(self.ideal(), x, y))
            .map(|b| plain_of(&b.symbol))
            .collect();
        let empty = self.alphabet().empty_char();
        let forbidden: BTreeSet<String> = self
            .alphabet()
            .plain_chars()
            .into_iter()
            .filter(|sym| sym != &empty && !present.contains(sym))
            .collect();
        if !forbidden.is_empty() {
            for block in drawing.filled_cells() {
                let plain = plain_of(&block.symbol);
                if forbidden.contains(&plain) {
                    issues.push(format!(
                        "line {} cell {}: symbol {} not allowed",
                        block.y,
                        block.x,
                        engine_core::py_repr_str(&plain)
                    ));
                }
            }
        }
        // Hand-mutated zero grid dimensions score zero with an
        // explicit issue instead of reaching verify_drawing;
        // a built task always has positive dimensions.
        let mut write = if self.task.width == 0 || self.task.height == 0 {
            issues.push(format!(
                "task grid is {}x{}; no answer can be correct",
                self.task.width, self.task.height
            ));
            WriteResult {
                result: 0.0,
                all_satisfied: false,
                test_a: None,
                test_b: None,
                rule_results: Vec::new(),
                form_issues: issues.clone(),
                n_filled: drawing.n_filled(),
                reference_size: self.ideal().n_filled(),
                verdict: 0.0,
                rules_satisfied: 0,
                rules_total: self.task.rules.len(),
                contentful_rules_satisfied: 0,
                cells_matching: 0,
                cells_total: 0,
                content_score: 0.0,
                content_cells_matching: 0,
                content_cells_total: self.content_positions.len(),
                form_score: 0.0,
                form_issue_count: issues.len(),
            }
        } else {
            verify_drawing(&self.task, drawing)
        };
        if !issues.is_empty() {
            write.verdict = 0.0;
            write.result = 0.0;
            let mut form_issues = issues.clone();
            form_issues.extend(write.form_issues.iter().cloned());
            write.form_issues = form_issues;
            write.form_issue_count = write.form_issues.len();
            write.form_score =
                0.0f64.max(1.0 - issues.len() as f64 / 1.max(self.task.height) as f64);
        }
        let relation_results = self.check_relations(rows);
        let ideal = self.ideal();
        let mut seg_correct = vec![0usize; self.segments.len()];
        let mut seg_total = vec![0usize; self.segments.len()];
        let segment_of = |x: i64, y: i64| -> Option<usize> {
            self.segment_bboxes
                .iter()
                .position(|(x0, y0, x1, y1)| *x0 <= x && x <= *x1 && *y0 <= y && y <= *y1)
        };
        let (mut content_correct, mut both_filled, mut symbol_correct) = (0usize, 0usize, 0usize);
        for &(x, y) in &self.content_positions {
            let seg = segment_of(x, y);
            if let Some(seg) = seg {
                seg_total[seg] += 1;
            }
            // Bounds-safe: a wrong-size answer drawing (or a
            // malformed task) scores zero, never panics.
            let ans = cell_of(drawing, x, y);
            let ref_cell = cell_of(ideal, x, y);
            if let (Some(ans), Some(ref_cell)) = (ans, ref_cell) {
                both_filled += 1;
                if ans.symbol == ref_cell.symbol {
                    symbol_correct += 1;
                    content_correct += 1;
                    if let Some(seg) = seg {
                        seg_correct[seg] += 1;
                    }
                }
            }
        }
        let n_content = self.content_positions.len();
        let filled_ans = drawing.filled_cells();
        let ans_bbox: Option<BBox> = if filled_ans.is_empty() {
            None
        } else {
            Some((
                filled_ans.iter().map(|b| b.x as i64).min().unwrap_or(0),
                filled_ans.iter().map(|b| b.y as i64).min().unwrap_or(0),
                filled_ans.iter().map(|b| b.x as i64).max().unwrap_or(0),
                filled_ans.iter().map(|b| b.y as i64).max().unwrap_or(0),
            ))
        };
        let ideal_filled = ideal.filled_cells();
        // Building rejects inkless content, so a built task's
        // ideal is never empty; a hand-assembled task still
        // scores instead of panicking on an empty ideal.
        let ideal_bbox: Option<BBox> = if ideal_filled.is_empty() {
            None
        } else {
            Some((
                ideal_filled.iter().map(|b| b.x as i64).min().unwrap_or(0),
                ideal_filled.iter().map(|b| b.y as i64).min().unwrap_or(0),
                ideal_filled.iter().map(|b| b.x as i64).max().unwrap_or(0),
                ideal_filled.iter().map(|b| b.y as i64).max().unwrap_or(0),
            ))
        };
        let ideal_ink_bbox: BBox = ideal_bbox.unwrap_or((0, 0, -1, -1));
        let diagnostics = AxesDiagnostics {
            // No content positions is no evidence, never a
            // vacuous perfect score (a built task always has
            // content ink).
            content_score: if n_content > 0 {
                content_correct as f64 / n_content as f64
            } else {
                0.0
            },
            segment_scores: (0..self.segments.len())
                .map(|i| {
                    if seg_total[i] > 0 {
                        seg_correct[i] as f64 / seg_total[i] as f64
                    } else {
                        1.0
                    }
                })
                .collect(),
            scripts: self.segments.iter().map(|s| s.script.clone()).collect(),
            alphabet_symbol_accuracy: if both_filled > 0 {
                symbol_correct as f64 / both_filled as f64
            } else {
                0.0
            },
            scale_x: self.spec.scale_x,
            scale_y: self.spec.scale_y,
            layout: self.spec.layout.clone(),
            answer_ink_bbox: ans_bbox,
            ideal_ink_bbox,
            ink_bbox_exact: ans_bbox == ideal_bbox,
            relations: self
                .relations()
                .iter()
                .zip(relation_results.iter())
                .map(|(rel, ok)| (rel.kind.clone(), *ok))
                .collect(),
            all_relations_satisfied: relation_results.iter().all(|ok| *ok),
        };
        AxesResult {
            write,
            relation_results,
            diagnostics,
            form_issues: issues,
        }
    }
}

/// Build one task at one point of the axis product. Err on any
/// invalid axis combination or if content+relations do not
/// fit a forced grid (never clips).
pub fn build_axes_task(spec: &AxesSpec, seed: i64, certify: bool) -> Result<AxesTask, String> {
    let alphabet = &spec.alphabet;
    let relations = &spec.relations;
    if seed < 0 {
        return Err(format!("seed must be a non-negative integer, got {seed}"));
    }
    if spec.padding < 0 {
        return Err("padding must be >= 0".to_string());
    }
    if spec.padding > MAX_GRID_DIM {
        return Err(format!("padding must be <= {MAX_GRID_DIM}"));
    }
    for (name, dim) in [("width", spec.width), ("height", spec.height)] {
        if let Some(dim) = dim {
            if !(1..=MAX_GRID_DIM).contains(&dim) {
                return Err(format!("{name} must be 1..={MAX_GRID_DIM}, got {dim}"));
            }
        }
    }
    // Re-validate alphabet and relations: both structs have
    // public fields, so a directly-constructed malformed value
    // (empty symbols, unknown kind, negative part index, ...)
    // is a clean error here, never a panic downstream.
    Alphabet::try_new(
        &alphabet.kind,
        alphabet.symbols.clone(),
        &alphabet.pattern,
        &alphabet.letter,
    )?;
    for rel in relations {
        Relation::try_new(
            &rel.kind,
            &rel.first,
            &rel.second,
            rel.gap,
            rel.part_a,
            rel.part_b,
        )?;
        if rel.gap > MAX_GRID_DIM {
            return Err(format!("relation gap must be <= {MAX_GRID_DIM}"));
        }
    }
    if !is_valid_token(&spec.color) {
        return Err(format!(
            "invalid colour {}",
            engine_core::py_repr_str(&spec.color)
        ));
    }
    let segments = coerce_segments(&spec.segments)?;
    let touching: Vec<&Relation> = relations
        .iter()
        .filter(|r| r.kind == "parts_touching")
        .collect();
    for rel in &touching {
        if rel.part_a.max(rel.part_b) >= segments.len() as i64 {
            return Err("parts_touching needs that many segments".to_string());
        }
    }
    let gap = match spec.segment_gap_cells {
        Some(g) => g,
        None => {
            if touching.is_empty() {
                2
            } else {
                0
            }
        }
    };
    if !touching.is_empty() && gap != 0 {
        return Err("parts_touching requires segment_gap_cells=0 \
             (parts must meet with no empty column/row between)"
            .to_string());
    }
    let mut deco_symbols: Vec<String> = Vec::new();
    for rel in relations {
        for sym in rel.decoration_symbols() {
            if alphabet.plain_chars().contains(&sym) || sym == alphabet.empty_char() {
                return Err(format!(
                    "relation symbol {} collides with the \
                     drawing alphabet -- not identifiable",
                    engine_core::py_repr_str(&sym)
                ));
            }
            if deco_symbols.contains(&sym) {
                return Err(format!(
                    "relation symbol {} used by two relations \
                     -- not identifiable",
                    engine_core::py_repr_str(&sym)
                ));
            }
            deco_symbols.push(sym);
        }
    }
    for rel in relations {
        if rel.kind == "letter_beside_symbol" && alphabet.plain_chars().contains(&rel.first) {
            return Err(format!(
                "beside-letter {} collides with the \
                 drawing alphabet -- not identifiable",
                engine_core::py_repr_str(&rel.first)
            ));
        }
    }

    let composed = compose_segments(
        &SpecSegments::List(segments.iter().cloned().map(SegmentArg::Segment).collect()),
        spec.scale_x,
        spec.scale_y,
        &spec.layout,
        spec.char_spacing,
        gap,
    )?;
    if composed.cells.is_empty() {
        // Empty/whitespace-only (inkless) content: the ideal
        // would have no answer ink. Clean error, never the
        // empty-ideal panic from task construction, and
        // relation decorations do not rescue it.
        return Err("segments contain no ink (empty or whitespace-only text)".to_string());
    }
    let (cw, ch) = (composed.width, composed.height);
    let content_set: HashSet<(i64, i64)> = composed.cells.iter().map(|(k, _)| *k).collect();

    let mut deco: Vec<((i64, i64), String)> = Vec::new();
    fn put(
        deco: &mut Vec<((i64, i64), String)>,
        content_set: &HashSet<(i64, i64)>,
        x: i64,
        y: i64,
        sym: &str,
    ) -> Result<(), String> {
        if content_set.contains(&(x, y)) {
            return Err("relation decoration overlaps content".to_string());
        }
        if let Some(entry) = deco.iter_mut().find(|(k, _)| *k == (x, y)) {
            if entry.1 != sym {
                return Err("relation decorations overlap".to_string());
            }
            entry.1 = sym.to_string();
        } else {
            deco.push(((x, y), sym.to_string()));
        }
        Ok(())
    }
    let has_between_rows = relations.iter().any(|r| r.kind == "between_rows");
    let mut beside_at: Option<(i64, i64)> = None;
    for rel in relations {
        match rel.kind.as_str() {
            "between_columns" => {
                for y in 0..ch {
                    put(&mut deco, &content_set, -1, y, &rel.first)?;
                    put(&mut deco, &content_set, cw, y, &rel.second)?;
                }
            }
            "between_rows" => {
                for x in 0..cw {
                    put(&mut deco, &content_set, x, -1, &rel.first)?;
                    put(&mut deco, &content_set, x, ch, &rel.second)?;
                }
            }
            "letter_beside_symbol" => {
                let pair_y = if has_between_rows { ch + 2 } else { ch + 1 };
                put(&mut deco, &content_set, 0, pair_y, &rel.first)?;
                put(&mut deco, &content_set, 1, pair_y, &rel.second)?;
                beside_at = Some((0, pair_y));
            }
            _ => {}
        }
    }
    let frame_rels: Vec<&Relation> = relations
        .iter()
        .filter(|r| r.kind == "inside_frame")
        .collect();
    if frame_rels.len() > 1 {
        return Err("at most one inside_frame relation".to_string());
    }
    let mut frame_rel: Option<(BBox, String)> = None;
    if let Some(rel) = frame_rels.first() {
        let mut xs: Vec<i64> = vec![0, cw - 1];
        xs.extend(deco.iter().map(|((x, _), _)| *x));
        let mut ys: Vec<i64> = vec![0, ch - 1];
        ys.extend(deco.iter().map(|((_, y), _)| *y));
        let fx0 = xs.iter().min().unwrap() - rel.gap - 1;
        let fy0 = ys.iter().min().unwrap() - rel.gap - 1;
        let fx1 = xs.iter().max().unwrap() + rel.gap + 1;
        let fy1 = ys.iter().max().unwrap() + rel.gap + 1;
        for x in fx0..=fx1 {
            put(&mut deco, &content_set, x, fy0, &rel.first)?;
            put(&mut deco, &content_set, x, fy1, &rel.first)?;
        }
        for y in fy0..=fy1 {
            put(&mut deco, &content_set, fx0, y, &rel.first)?;
            put(&mut deco, &content_set, fx1, y, &rel.first)?;
        }
        frame_rel = Some(((fx0, fy0, fx1, fy1), rel.first.clone()));
    }

    let mut all_x: Vec<i64> = vec![0, cw - 1];
    all_x.extend(deco.iter().map(|((x, _), _)| *x));
    let mut all_y: Vec<i64> = vec![0, ch - 1];
    all_y.extend(deco.iter().map(|((_, y), _)| *y));
    let (min_x, max_x) = (*all_x.iter().min().unwrap(), *all_x.iter().max().unwrap());
    let (min_y, max_y) = (*all_y.iter().min().unwrap(), *all_y.iter().max().unwrap());
    let (extent_w, extent_h) = (max_x - min_x + 1, max_y - min_y + 1);
    let width = spec.width.unwrap_or(extent_w + 2 * spec.padding);
    let height = spec.height.unwrap_or(extent_h + 2 * spec.padding);
    if width > MAX_GRID_DIM
        || height > MAX_GRID_DIM
        || width
            .checked_mul(height)
            .is_none_or(|cells| cells > MAX_GRID_CELLS)
    {
        return Err(format!("grid {width}x{height} is too large"));
    }
    if extent_w > width || extent_h > height {
        return Err(format!(
            "content+relations need {extent_w}x{extent_h}, forced \
             grid is {width}x{height} -- refusing to clip"
        ));
    }
    let ox = (width - extent_w) / 2 - min_x;
    let oy = (height - extent_h) / 2 - min_y;

    let mut sorted_cells: Vec<&((i64, i64), CellInfo)> = composed.cells.iter().collect();
    sorted_cells.sort_by_key(|((x, y), _)| (*y, *x));
    let mut content_plain: Vec<((i64, i64), String)> = Vec::new();
    for (seq, ((x, y), info)) in sorted_cells.iter().enumerate() {
        content_plain.push((
            (x + ox, y + oy),
            alphabet.symbol_for(x + ox, y + oy, info.ink, seq),
        ));
    }
    let deco_final: Vec<((i64, i64), String)> = deco
        .iter()
        .map(|((x, y), sym)| ((x + ox, y + oy), sym.clone()))
        .collect();

    let mut internal_by_plain: Vec<(String, String)> = Vec::new();
    for sym in alphabet.plain_chars().iter().chain(deco_symbols.iter()) {
        let token = internal_token(sym)?;
        if let Some(entry) = internal_by_plain.iter_mut().find(|(k, _)| k == sym) {
            entry.1 = token;
        } else {
            internal_by_plain.push((sym.clone(), token));
        }
    }
    let distinct_tokens: BTreeSet<&String> = internal_by_plain.iter().map(|(_, v)| v).collect();
    if distinct_tokens.len() != internal_by_plain.len() {
        return Err("plain symbols map to colliding internal tokens".to_string());
    }
    let plain_by_internal: Vec<(String, String)> = internal_by_plain
        .iter()
        .map(|(k, v)| (v.clone(), k.clone()))
        .collect();
    let internal_of = |sym: &str| -> String {
        internal_by_plain
            .iter()
            .find(|(k, _)| k == sym)
            .map(|(_, v)| v.clone())
            .unwrap_or_else(|| sym.to_string())
    };

    let mut merged: Vec<((i64, i64), String)> = content_plain.clone();
    for (key, sym) in &deco_final {
        if let Some(entry) = merged.iter_mut().find(|(k, _)| k == key) {
            entry.1 = sym.clone();
        } else {
            merged.push((*key, sym.clone()));
        }
    }
    let blocks: Vec<Block> = merged
        .iter()
        .map(|((x, y), sym)| {
            Block::new(
                *x as usize,
                *y as usize,
                spec.color.clone(),
                internal_of(sym),
            )
        })
        .collect();
    let ideal = Drawing::from_cells(width as usize, height as usize, blocks);
    let empty = alphabet.empty_char();
    let mut grid: Vec<Vec<String>> = vec![vec![empty.clone(); width as usize]; height as usize];
    for ((x, y), sym) in &merged {
        grid[*y as usize][*x as usize] = sym.clone();
    }
    let plain_rows: Vec<String> = grid.iter().map(|row| row.join("")).collect();

    let answer_bbox: BBox = (ox, oy, ox + cw - 1, oy + ch - 1);
    let segment_bboxes: Vec<BBox> = composed
        .segment_bboxes
        .iter()
        .map(|(x0, y0, x1, y1)| (x0 + ox, y0 + oy, x1 + ox, y1 + oy))
        .collect();
    let frame_bbox: Option<BBox> = frame_rel
        .as_ref()
        .map(|((fx0, fy0, fx1, fy1), _)| (fx0 + ox, fy0 + oy, fx1 + ox, fy1 + oy));

    let rules = private_rules(&ideal, &spec.color);
    let mut symbols: Vec<String> = internal_by_plain.iter().map(|(_, v)| v.clone()).collect();
    symbols.sort();
    let (mut unique, mut method) = (false, "axes-construction".to_string());
    let mut detail = "ideal correct by construction (glyph composition + \
                      relation decorations); private constraints pin the \
                      ideal; public conditions alone do not"
        .to_string();
    if certify {
        let t0 = Instant::now();
        let result = prove_unique(
            &rules,
            &ideal,
            width as usize,
            height as usize,
            std::slice::from_ref(&spec.color),
            &symbols,
            true,
        );
        if result.status == "proven" {
            unique = true;
            method = "propagation(private-constraints)".to_string();
            detail += &format!(
                "; prove_unique certified in {:.2}s",
                t0.elapsed().as_secs_f64()
            );
        } else {
            detail += &format!(
                "; prove_unique status={} (not certified at this size)",
                result.status
            );
        }
    }

    // Prompt-only fairness fix (prompt-wording siblings audit
    // 2026-12-20, following the semantic fix): the answer/part
    // rectangles are named composition blocks, not ink bounding
    // boxes (ink need not touch their sides, and relation
    // symbols lie outside the answer block); a body/dot symbol
    // is promised only when that ink class really occurs, merged
    // or patterned dot cells are stated, alphabet symbols that
    // never appear are named as absent and dropped from the
    // allowed list, and direction (both ways), isolated Arabic
    // forms and glyph-cell sizes are stated. The ideal, spec,
    // seeds and selection are untouched. (The verifier was
    // aligned with this wording later, 2026-12-20: an alphabet
    // symbol absent from the ideal's answer cells is now a
    // form issue when used; see `score`.)
    let seg_text = segments
        .iter()
        .enumerate()
        .map(|(i, seg)| {
            let rtl = get_script(&seg.script).map(|s| s.rtl).unwrap_or(false);
            let direction = if rtl && seg.script == "arabic" {
                " (Arabic letters in isolated forms, read right to left, \
                 first character rightmost, glyphs not mirrored)"
            } else if rtl {
                " (read right to left, first character rightmost, \
                 glyphs not mirrored)"
            } else {
                " (read left to right, first character leftmost)"
            };
            format!(
                "part {i}: the {} text {}{}",
                seg.script,
                engine_core::py_repr_str(&seg.text),
                direction
            )
        })
        .collect::<Vec<_>>()
        .join("; ");
    let glyph_sizes = segments
        .iter()
        .enumerate()
        .map(|(i, seg)| {
            let mut sizes: BTreeSet<(usize, usize)> = BTreeSet::new();
            for ch in seg.text.chars() {
                if let Ok(rows) = glyph_rows_axes(&ch.to_string(), Some(&seg.script)) {
                    sizes.insert((rows.first().map_or(0, |r| r.chars().count()), rows.len()));
                }
            }
            let sizes = sizes
                .iter()
                .map(|(w, h)| format!("{w} wide by {h} tall"))
                .collect::<Vec<_>>()
                .join(" and ");
            format!("part {i}: {sizes}")
        })
        .collect::<Vec<_>>()
        .join("; ");
    let has_dot_ink = composed.cells.iter().any(|(_, info)| info.ink == 'o');
    let has_body_ink = composed.cells.iter().any(|(_, info)| info.ink == '#');
    let body_dot = alphabet.kind == "two_symbol" && alphabet.pattern == "body_dot";
    let alphabet_text = if body_dot && has_body_ink && !has_dot_ink {
        format!(
            "only the symbol {} for every filled answer cell; there are no dot \
             cells in this drawing",
            engine_core::py_repr_str(&alphabet.symbols[0])
        )
    } else if body_dot && has_dot_ink && !has_body_ink {
        format!(
            "only the symbol {} for every filled answer cell; there are \
             no body cells in this drawing, every filled answer cell is \
             a dot cell",
            engine_core::py_repr_str(&alphabet.symbols[1])
        )
    } else if !has_dot_ink && !has_body_ink {
        "no filled answer cells; there are no dot cells in this drawing".to_string()
    } else {
        // Scope the alphabet rule to answer cells: relation
        // decorations are filled cells with other symbols.
        let mut text = alphabet
            .describe()
            .replace("for every filled cell", "for every filled answer cell")
            .replace("filled cells alternate", "filled answer cells alternate")
            .replace("for filled cells and", "for filled answer cells and");
        if has_dot_ink && alphabet.kind == "one_symbol" {
            text += &format!(
                "; the glyphs' dot cells are drawn with the same symbol \
                 {} as the body and are not distinguished from body cells",
                engine_core::py_repr_str(&alphabet.symbols[0])
            );
        } else if has_dot_ink && !body_dot {
            text += "; dot cells follow the same rule as body cells and \
                     are not distinguished by ink class";
        } else if !has_dot_ink {
            text += "; there are no dot cells in this drawing";
        }
        text
    };
    // Alphabet symbols that never appear among filled answer
    // cells (e.g. one checker parity, an unused letter): name
    // them absent instead of letting the alphabet rule read as
    // an existence promise. The body/dot cases above already
    // state their absence, so they are not repeated here.
    let present: BTreeSet<&String> = content_plain.iter().map(|(_, s)| s).collect();
    let absent: Vec<String> = alphabet
        .plain_chars()
        .into_iter()
        .filter(|s| !present.contains(s))
        .collect();
    let absent_text = if absent.is_empty() || body_dot || content_plain.is_empty() {
        String::new()
    } else {
        format!(
            " The symbol(s) {} do not appear among the answer's filled cells.",
            absent
                .iter()
                .map(|s| engine_core::py_repr_str(s))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    let layout_text = if spec.layout == "row" {
        format!(
            "the parts side by side left to right, bottom-aligned, \
             with {gap} empty column(s) between part blocks"
        )
    } else {
        format!(
            "the parts stacked top to bottom, left-aligned, \
             with {gap} empty row(s) between part blocks"
        )
    };
    let mut sentences: Vec<String> = vec![
        format!("Draw {seg_text}, as glyphs, {layout_text}."),
        format!(
            "Each character is drawn in the conventional block-letter \
             form of a fixed pixel font. Glyph cell sizes in base \
             pixels: {glyph_sizes}. Each glyph pixel becomes a block \
             {} cell(s) wide and {} cell(s) tall (the horizontal and \
             vertical scale factors); glyphs inside a part are \
             separated by {} glyph-pixel(s) and bottom-aligned \
             within the part's block.",
            spec.scale_x, spec.scale_y, spec.char_spacing
        ),
        format!(
            "Draw on a {width} by {height} grid, x from 0 to {} left \
             to right, y from 0 to {} top to bottom, using {}.{absent_text}",
            width - 1,
            height - 1,
            alphabet_text
        ),
        format!(
            "The answer's composition block (the rectangle spanning \
             the parts' glyph cells and the spacing between them, \
             including any empty rows or columns at the edges of \
             glyph cells) is exactly x {} to {}, y {} to {}; ink \
             need not touch all four sides of this block. Relation \
             symbols, if any, lie outside this block; every other \
             cell outside this block is empty, and cells inside \
             this block not filled by glyphs are empty.",
            answer_bbox.0, answer_bbox.2, answer_bbox.1, answer_bbox.3
        ),
    ];
    for (i, bb) in segment_bboxes.iter().enumerate() {
        sentences.push(format!(
            "Part {i}'s composition block is exactly x {} to {}, \
             y {} to {}; ink need not touch all four sides of it.",
            bb.0, bb.2, bb.1, bb.3
        ));
    }
    for rel in relations {
        match rel.kind.as_str() {
            "between_columns" => sentences.push(format!(
                "The answer sits between two symbols that touch it: \
                 column x={} is filled with {} for every row of the \
                 answer, and column x={} is filled with {} for every \
                 row of the answer.",
                answer_bbox.0 - 1,
                engine_core::py_repr_str(&rel.first),
                answer_bbox.2 + 1,
                engine_core::py_repr_str(&rel.second)
            )),
            "between_rows" => sentences.push(format!(
                "The answer sits between two symbols that touch it: \
                 row y={} is filled with {} for every column of the \
                 answer, and row y={} is filled with {} for every \
                 column of the answer.",
                answer_bbox.1 - 1,
                engine_core::py_repr_str(&rel.first),
                answer_bbox.3 + 1,
                engine_core::py_repr_str(&rel.second)
            )),
            "letter_beside_symbol" => {
                let (bx, by) = beside_at.expect("beside relation placed");
                sentences.push(format!(
                    "Below the answer, the letter {} at ({}, {}) sits \
                     beside the symbol {} at ({}, {}), sharing a side.",
                    engine_core::py_repr_str(&rel.first),
                    bx + ox,
                    by + oy,
                    engine_core::py_repr_str(&rel.second),
                    bx + ox + 1,
                    by + oy
                ));
            }
            "parts_touching" => sentences.push(format!(
                "Part {} and part {} touch: they meet with no empty \
                 {} between their blocks.",
                rel.part_a,
                rel.part_b,
                if spec.layout == "row" {
                    "column"
                } else {
                    "row"
                }
            )),
            "inside_frame" => {
                let fb = frame_bbox.expect("frame relation placed");
                sentences.push(format!(
                    "The whole drawing sits inside a frame of {}: the \
                     rectangle x {} to {}, y {} to {} has its border \
                     filled with {}, with {} empty cell(s) between \
                     the drawing and the frame.",
                    engine_core::py_repr_str(&rel.first),
                    fb.0,
                    fb.2,
                    fb.1,
                    fb.3,
                    engine_core::py_repr_str(&rel.first),
                    rel.gap
                ));
            }
            _ => {}
        }
    }
    if spec.public_count {
        sentences.push(format!(
            "Exactly {} cells are filled in total (answer plus \
             relation symbols).",
            ideal.n_filled()
        ));
    }
    // Allowed list names only characters that actually occur:
    // absent alphabet symbols and an empty-cell character with
    // no empty cells are dropped; the verifier likewise
    // rejects absent alphabet symbols as form issues.
    let has_empty_cells = (merged.len() as i64) < width * height;
    let allowed_set: BTreeSet<String> = internal_by_plain
        .iter()
        .map(|(k, _)| k.clone())
        .filter(|k| !absent.contains(k))
        .chain(has_empty_cells.then(|| empty.clone()))
        .collect();
    let allowed_text = allowed_set
        .iter()
        .map(|c| engine_core::py_repr_str(c))
        .collect::<Vec<_>>()
        .join(", ");
    sentences.push(format!(
        "Answer with exactly {height} lines of exactly {width} \
         characters each, using only {allowed_text}. No other text."
    ));
    let prompt = sentences.join(" ");
    let empty_char = empty.chars().next().unwrap_or('.');
    for row in &plain_rows {
        let stripped = row.trim_matches(empty_char);
        if !stripped.is_empty() && stripped.chars().count() > 2 && prompt.contains(row.as_str()) {
            return Err("axes task prompt leaks an ideal row".to_string());
        }
    }

    let mut task = Task::new(
        format!("axes-{seed}"),
        seed as u64,
        width as usize,
        height as usize,
        "irregular",
        "constrained",
        symbols,
        vec![spec.color.clone()],
        rules,
        ideal,
    );
    task.description = format!(
        "AXES segments=[{}] alphabet={}/{} scale=({},{}) layout={} \
         relations=[{}]",
        segments
            .iter()
            .map(|s| format!(
                "({}, {})",
                engine_core::py_repr_str(&s.script),
                engine_core::py_repr_str(&s.text)
            ))
            .collect::<Vec<_>>()
            .join(", "),
        alphabet.kind,
        alphabet.pattern,
        spec.scale_x,
        spec.scale_y,
        spec.layout,
        relations
            .iter()
            .map(|r| engine_core::py_repr_str(&r.kind))
            .collect::<Vec<_>>()
            .join(", ")
    );
    task.prompt = prompt;
    task.unique = unique;
    task.uniqueness_method = method;
    task.uniqueness_detail = detail;
    task.position_rule_fraction = 0.0;
    task.global_only_unique = unique;

    let axes_task = AxesTask {
        task,
        spec: spec.clone(),
        segments,
        answer_bbox,
        segment_bboxes,
        frame_bbox,
        plain_ideal_rows: plain_rows.clone(),
        content_positions: content_plain.iter().map(|(k, _)| *k).collect(),
        decoration_cells: deco_final,
        internal_by_plain,
        plain_by_internal,
    };
    let failed: Vec<String> = relations
        .iter()
        .zip(axes_task.check_relations(&plain_rows).iter())
        .filter(|(_, ok)| !**ok)
        .map(|(rel, _)| rel.kind.clone())
        .collect();
    if !failed.is_empty() {
        return Err(format!(
            "ideal fails its own relations: [{}]",
            failed
                .iter()
                .map(|k| engine_core::py_repr_str(k))
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    Ok(axes_task)
}

// ---------------------------------------------------------------------------
// Seed-random axis selection + parameter-space counting
// ---------------------------------------------------------------------------

fn words_for(script: &str) -> &'static [&'static str] {
    match script {
        "arabic" => &[
            "سلام", "كتاب", "نور", "قمر", "شمس", "باب", "علم", "حلم", "رسم", "قلب",
        ],
        "latin" => &[
            "CAT", "Code", "Sun", "PLAN", "axis", "Grid", "wolf", "STAR", "moon", "Byte",
        ],
        "german" => &[
            "Ähre", "Öl", "Übung", "Grün", "schön", "Füße", "Mädchen", "groß", "Tür", "Bär",
        ],
        "digits" => &[
            "7", "42", "105", "2026", "99", "314", "8", "1234", "60", "271",
        ],
        _ => &["?", "!", "?!", "...", "+", "=", "?!?", ":-)", "(*)", "/"],
    }
}

/// Content combos.
pub const CONTENT_COMBOS: [&[&str]; 12] = [
    &["arabic"],
    &["latin"],
    &["german"],
    &["digits"],
    &["arabic", "german", "digits"],
    &["latin", "digits"],
    &["german", "digits"],
    &["arabic", "latin"],
    &["latin", "punctuation"],
    &["digits", "punctuation"],
    &["arabic", "digits"],
    &["german", "latin", "digits"],
];

/// Relation sets.
pub const RELATION_SETS: [&[&str]; 11] = [
    &[],
    &["between_columns"],
    &["between_rows"],
    &["inside_frame"],
    &["letter_beside_symbol"],
    &["parts_touching"],
    &["between_columns", "inside_frame"],
    &["between_rows", "inside_frame"],
    &["parts_touching", "inside_frame"],
    &["parts_touching", "between_columns"],
    &["letter_beside_symbol", "inside_frame"],
];

const SCALE_CHOICES: [i64; 3] = [1, 2, 3];
const LAYOUTS: [&str; 2] = ["row", "column"];

fn deco_needed(kind: &str) -> i64 {
    match kind {
        "between_columns" | "between_rows" => 2,
        "inside_frame" | "letter_beside_symbol" => 1,
        _ => 0,
    }
}

fn falling(n: i64, k: i64) -> i64 {
    let mut out: i64 = 1;
    for i in 0..k {
        out *= n - i;
    }
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// Parameter space record (see the module documentation).
pub struct ParameterSpace {
    /// Content options.
    pub content_options: i64,
    /// Multi-part content options.
    pub content_options_multi_part: i64,
    /// Alphabet options.
    pub alphabet_options: i64,
    /// Scale options.
    pub scale_options: i64,
    /// Layout options.
    pub layout_options: i64,
    /// Relation options (nominal).
    pub relation_options_nominal: i64,
    /// Relation options (lower bound).
    pub relation_options_lower: i64,
    /// Colour options.
    pub color_options: i64,
    /// Nominal total.
    pub nominal_total: i64,
    /// Lower-bound total.
    pub lower_bound_total: i64,
}

impl ParameterSpace {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        format!(
            "{{\"breakdown\": {{\"content_options\": {}, \
             \"content_options_multi_part\": {}, \
             \"alphabet_options\": {}, \"scale_options\": {}, \
             \"layout_options\": {}, \
             \"relation_options_nominal\": {}, \
             \"relation_options_lower\": {}, \"color_options\": {}}}, \
             \"nominal_total\": {}, \"lower_bound_total\": {}}}",
            self.content_options,
            self.content_options_multi_part,
            self.alphabet_options,
            self.scale_options,
            self.layout_options,
            self.relation_options_nominal,
            self.relation_options_lower,
            self.color_options,
            self.nominal_total,
            self.lower_bound_total
        )
    }
}

/// Combinatorial size of the bounded generator's parameter
/// space (see `engine/axes.py` for nominal vs lower bound).
pub fn parameter_space_size() -> ParameterSpace {
    let p = SYMBOL_POOL.len() as i64;
    let content: i64 = CONTENT_COMBOS
        .iter()
        .map(|combo| {
            combo
                .iter()
                .map(|s| words_for(s).len() as i64)
                .product::<i64>()
        })
        .sum();
    let content_multi: i64 = CONTENT_COMBOS
        .iter()
        .filter(|combo| combo.len() > 1)
        .map(|combo| {
            combo
                .iter()
                .map(|s| words_for(s).len() as i64)
                .product::<i64>()
        })
        .sum();
    let alphabet = p + p * (p - 1) * 3 + p * LETTER_POOL.len() as i64 * 4;
    let scale = (SCALE_CHOICES.len() as i64).pow(2);
    let layout = LAYOUTS.len() as i64;
    let relation_options = |deco_pool: i64| -> i64 {
        let mut total: i64 = 0;
        for rel_set in RELATION_SETS {
            let need: i64 = rel_set.iter().map(|k| deco_needed(k)).sum();
            let mut options = falling(deco_pool, need);
            if rel_set.contains(&"letter_beside_symbol") {
                options *= LETTER_POOL.len() as i64;
            }
            total += options;
        }
        total
    };
    let relations_nominal = relation_options(p);
    let relations_lower = relation_options(p - 2);
    let color_options = COLORS.len() as i64;
    ParameterSpace {
        content_options: content,
        content_options_multi_part: content_multi,
        alphabet_options: alphabet,
        scale_options: scale,
        layout_options: layout,
        relation_options_nominal: relations_nominal,
        relation_options_lower: relations_lower,
        color_options,
        nominal_total: content * alphabet * scale * layout * relations_nominal * color_options,
        lower_bound_total: content_multi
            * alphabet
            * scale
            * layout
            * relations_lower
            * color_options,
    }
}

/// Sample every axis independently from `seed` (deterministic:
/// same seed, same task; RNG call order is Python's exactly).
// Explicit derefs below are required by rustc 1.87 type inference
// (the declared MSRV); newer clippy would auto-deref them.
#[allow(clippy::explicit_auto_deref)]
pub fn generate_axes_task(seed: i64, certify: bool) -> Result<AxesTask, String> {
    if seed < 0 {
        return Err(format!("seed must be a non-negative integer, got {seed}"));
    }
    let mut rng = PyRandom::seed_i128(seed as i128);
    let combo = *rng.choice(&CONTENT_COMBOS);
    let segments: Vec<Segment> = combo
        .iter()
        .map(|script| Segment::new(*script, *rng.choice(words_for(script))))
        .collect();
    let kind = *rng.choice(&["one_symbol", "two_symbol", "symbol_letter"]);
    let alphabet = if kind == "one_symbol" {
        one_symbol(*rng.choice(&SYMBOL_POOL))
    } else if kind == "two_symbol" {
        let pair = rng.sample(&SYMBOL_POOL, 2);
        let pattern = *rng.choice(&["body_dot", "checker", "fg_bg"]);
        two_symbol(pair[0], pair[1], pattern)
    } else {
        let symbol = *rng.choice(&SYMBOL_POOL);
        let letter_pool: Vec<String> = LETTER_POOL.chars().map(|c| c.to_string()).collect();
        let letter = rng.choice(&letter_pool).clone();
        let rule = *rng.choice(&["parity", "row", "column", "sequential"]);
        symbol_letter(symbol, &letter, rule)
    };
    let layout = *rng.choice(&LAYOUTS);
    let segments_arg =
        SpecSegments::List(segments.iter().cloned().map(SegmentArg::Segment).collect());
    let probe = compose_segments(&segments_arg, 1, 1, layout, 1, 2)?;
    let mut sx_choices: Vec<i64> = SCALE_CHOICES
        .iter()
        .copied()
        .filter(|s| probe.width * s <= 96)
        .collect();
    if sx_choices.is_empty() {
        sx_choices = vec![1];
    }
    let mut sy_choices: Vec<i64> = SCALE_CHOICES
        .iter()
        .copied()
        .filter(|s| probe.height * s <= 64)
        .collect();
    if sy_choices.is_empty() {
        sy_choices = vec![1];
    }
    let scale_x = *rng.choice(&sx_choices);
    let scale_y = *rng.choice(&sy_choices);
    let mut rel_kinds: Vec<&str> = rng.choice(&RELATION_SETS).to_vec();
    if segments.len() < 2 {
        rel_kinds.retain(|k| *k != "parts_touching");
    }
    let mut deco_pool: Vec<String> = SYMBOL_POOL
        .iter()
        .filter(|s| !alphabet.plain_chars().iter().any(|c| c == *s) && **s != alphabet.empty_char())
        .map(|s| s.to_string())
        .collect();
    rng.shuffle(&mut deco_pool);
    let mut relations: Vec<Relation> = Vec::new();
    for rel_kind in rel_kinds {
        match rel_kind {
            "between_columns" => {
                let left = deco_pool.pop().unwrap();
                let right = deco_pool.pop().unwrap();
                relations.push(between_columns(&left, &right));
            }
            "between_rows" => {
                let top = deco_pool.pop().unwrap();
                let bottom = deco_pool.pop().unwrap();
                relations.push(between_rows(&top, &bottom));
            }
            "inside_frame" => {
                let sym = deco_pool.pop().unwrap();
                relations.push(inside_frame(&sym, 1));
            }
            "letter_beside_symbol" => {
                let letters: Vec<String> = LETTER_POOL
                    .chars()
                    .map(|c| c.to_string())
                    .filter(|c| *c != alphabet.letter)
                    .collect();
                let letter = rng.choice(&letters).clone();
                let sym = deco_pool.pop().unwrap();
                relations.push(letter_beside_symbol(&letter, &sym));
            }
            "parts_touching" => relations.push(parts_touching(0, 1)),
            _ => unreachable!(),
        }
    }
    let mut spec = AxesSpec::new(segments_arg, alphabet);
    spec.scale_x = scale_x;
    spec.scale_y = scale_y;
    spec.layout = layout.to_string();
    spec.relations = relations;
    spec.padding = rng.randint(1, 3);
    spec.color = rng.choice(&COLORS).to_string();
    let mut task = build_axes_task(&spec, seed, false)?;
    if rng.random() < 0.5 {
        spec.width = Some(task.task.width as i64 + rng.randint(0, 4));
        spec.height = Some(task.task.height as i64 + rng.randint(0, 4));
        task = build_axes_task(&spec, seed, certify)?;
    } else if certify {
        task = build_axes_task(&spec, seed, true)?;
    }
    Ok(task)
}

#[derive(Clone, Debug, PartialEq)]
/// Axis summary record (see the module documentation).
pub struct AxisSummary {
    /// Script names.
    pub scripts: Vec<String>,
    /// Texts.
    pub texts: Vec<String>,
    /// Alphabet kind tag.
    pub alphabet_kind: String,
    /// Alphabet pattern tag.
    pub alphabet_pattern: String,
    /// Alphabet symbols.
    pub alphabet_symbols: Vec<String>,
    /// Alphabet letter.
    pub alphabet_letter: String,
    /// Horizontal scale factor.
    pub scale_x: i64,
    /// Vertical scale factor.
    pub scale_y: i64,
    /// Layout tag.
    pub layout: String,
    /// Spatial relations.
    pub relations: Vec<String>,
    /// Grid width in cells.
    pub width: usize,
    /// Grid height in cells.
    pub height: usize,
    /// Whether uniqueness was proven for this task.
    pub unique: bool,
}

impl AxisSummary {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let list = |v: &[String]| -> String {
            v.iter()
                .map(|s| engine_core::json_str(s))
                .collect::<Vec<_>>()
                .join(", ")
        };
        format!(
            "{{\"scripts\": [{}], \"texts\": [{}], \
             \"alphabet_kind\": {}, \"alphabet_pattern\": {}, \
             \"alphabet_symbols\": [{}], \"alphabet_letter\": {}, \
             \"scale_x\": {}, \"scale_y\": {}, \"layout\": {}, \
             \"relations\": [{}], \"width\": {}, \"height\": {}, \
             \"unique\": {}}}",
            list(&self.scripts),
            list(&self.texts),
            engine_core::json_str(&self.alphabet_kind),
            engine_core::json_str(&self.alphabet_pattern),
            list(&self.alphabet_symbols),
            engine_core::json_str(&self.alphabet_letter),
            self.scale_x,
            self.scale_y,
            engine_core::json_str(&self.layout),
            list(&self.relations),
            self.width,
            self.height,
            self.unique
        )
    }
}

/// The axis point a task sits at (for reporting/audits).
pub fn axis_summary(task: &AxesTask) -> AxisSummary {
    AxisSummary {
        scripts: task.segments.iter().map(|s| s.script.clone()).collect(),
        texts: task.segments.iter().map(|s| s.text.clone()).collect(),
        alphabet_kind: task.alphabet().kind.clone(),
        alphabet_pattern: task.alphabet().pattern.clone(),
        alphabet_symbols: task.alphabet().symbols.clone(),
        alphabet_letter: task.alphabet().letter.clone(),
        scale_x: task.spec.scale_x,
        scale_y: task.spec.scale_y,
        layout: task.spec.layout.clone(),
        relations: task.relations().iter().map(|r| r.kind.clone()).collect(),
        width: task.task.width,
        height: task.task.height,
        unique: task.task.unique,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// Distinctness battery record (see the module documentation).
pub struct DistinctnessBattery {
    /// Number of seeds.
    pub n_seeds: i64,
    /// Distinct prompts.
    pub distinct_prompts: usize,
    /// Distinct ideal drawings.
    pub distinct_ideals: usize,
    /// Distinct axis points.
    pub distinct_axis_points: usize,
}

impl DistinctnessBattery {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        format!(
            "{{\"n_seeds\": {}, \"distinct_prompts\": {}, \
             \"distinct_ideals\": {}, \"distinct_axis_points\": {}}}",
            self.n_seeds, self.distinct_prompts, self.distinct_ideals, self.distinct_axis_points
        )
    }
}

/// Empirical distinctness over a seed battery (uncertified
/// builds: distinctness, not uniqueness, is being measured).
pub fn distinctness_battery(n_seeds: i64, start_seed: i64) -> Result<DistinctnessBattery, String> {
    if n_seeds > 100_000 {
        return Err(format!(
            "distinctness battery is capped at 100000 seeds, got {n_seeds}"
        ));
    }
    if n_seeds < 0 || start_seed < 0 || start_seed.checked_add(n_seeds).is_none() {
        return Err(format!(
            "invalid seed range: start {start_seed}, count {n_seeds}"
        ));
    }
    let mut prompts: HashSet<String> = HashSet::new();
    let mut ideals: HashSet<String> = HashSet::new();
    let mut points: HashSet<String> = HashSet::new();
    for seed in start_seed..start_seed + n_seeds {
        let task = generate_axes_task(seed, false)?;
        prompts.insert(task.prompt().to_string());
        let mut cells: Vec<(usize, usize, String)> = task
            .ideal()
            .filled_cells()
            .iter()
            .map(|b| (b.x, b.y, b.symbol.clone()))
            .collect();
        cells.sort();
        ideals.insert(format!(
            "{}x{}:{cells:?}",
            task.task.width, task.task.height
        ));
        let summary = axis_summary(&task);
        points.insert(format!(
            "{:?}|{:?}|{}|{}|{:?}|{}|{}|{}|{}|{:?}|{}|{}",
            summary.scripts,
            summary.texts,
            summary.alphabet_kind,
            summary.alphabet_pattern,
            summary.alphabet_symbols,
            summary.alphabet_letter,
            summary.scale_x,
            summary.scale_y,
            summary.layout,
            summary.relations,
            summary.width,
            summary.height
        ));
    }
    Ok(DistinctnessBattery {
        n_seeds,
        distinct_prompts: prompts.len(),
        distinct_ideals: ideals.len(),
        distinct_axis_points: points.len(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builtin_scripts_and_german() {
        assert_eq!(
            list_scripts()[..5],
            ["arabic", "latin", "german", "digits", "punctuation"]
        );
        assert!(get_script("arabic").unwrap().rtl);
        for ch in ["Ä", "Ö", "Ü", "ä", "ö", "ü", "ß"] {
            assert!(get_script("german").unwrap().contains(ch), "{ch}");
        }
        for ch in "abcdefghijklmnopqrstuvwxyz".chars() {
            assert!(get_script("latin").unwrap().contains(&ch.to_string()));
        }
        let rows = glyph_rows_axes("ي", Some("arabic")).unwrap();
        let dot_rows: Vec<usize> = rows
            .iter()
            .filter(|r| r.contains('o'))
            .map(|r| r.matches('o').count())
            .collect();
        assert_eq!(dot_rows, vec![2]);
        let rows = glyph_rows_axes("Ä", Some("german")).unwrap();
        assert_eq!(rows.len(), 8);
        assert_eq!(rows[0], ".o.o.");
    }

    #[test]
    fn registry_rejections() {
        let dup = vec![
            ("a".to_string(), vec!["#".to_string()]),
            ("b".to_string(), vec!["#".to_string()]),
        ];
        assert!(register_script("testdup", &dup, false, false).is_err());
        let clash = vec![("A".to_string(), vec!["#".to_string()])];
        assert!(register_script("testclash", &clash, false, false).is_err());
        assert!(unregister_script("latin").is_err());
        assert!(register_script("latin", &clash, false, false).is_err());
        let glyphs = vec![
            ("α".to_string(), vec![".#.".to_string(), "#.#".to_string()]),
            ("β".to_string(), vec!["##.".to_string(), "#.#".to_string()]),
        ];
        register_script("testgreek", &glyphs, false, false).unwrap();
        assert_eq!(
            glyph_rows_axes("α", Some("testgreek")).unwrap(),
            vec![".#.".to_string(), "#.#".to_string()]
        );
        unregister_script("testgreek").unwrap();
        assert!(get_script("testgreek").is_err());
    }

    #[test]
    fn auto_segments_mixed() {
        let segs = auto_segments("سلام Ähre 42?!").unwrap();
        let kinds: Vec<&str> = segs.iter().map(|s| s.script.as_str()).collect();
        assert_eq!(
            kinds,
            [
                "arabic",
                "latin",
                "german",
                "latin",
                "digits",
                "punctuation"
            ]
        );
    }

    #[test]
    fn generated_task_ideal_scores_one() {
        for seed in [0, 1, 42] {
            let task = generate_axes_task(seed, false).unwrap();
            let answer = task.plain_ideal_rows.join("\n");
            let result = task.verify_axes_answer(&answer);
            assert_eq!(result.verdict(), 1.0, "seed {seed}");
            assert!(result.relation_results.iter().all(|ok| *ok));
            let again = generate_axes_task(seed, false).unwrap();
            assert_eq!(task.prompt(), again.prompt());
            assert_eq!(task.plain_ideal_rows, again.plain_ideal_rows);
        }
    }

    #[test]
    fn parameter_space_matches_python() {
        let space = parameter_space_size();
        assert_eq!(space.nominal_total, 25508671372800);
        assert_eq!(space.lower_bound_total, 17924677056000);
    }

    #[test]
    fn prompt_dot_block_and_direction() {
        // body_dot with no dot ink: no dot promise, no dot symbol
        // in the allowed list, block (not ink bbox) wording.
        let spec = AxesSpec::new(
            SpecSegments::Text("STAR".to_string()),
            two_symbol("#", "-", "body_dot"),
        );
        let task = build_axes_task(&spec, 0, false).unwrap();
        assert!(
            !task.prompt().contains("for dot cells"),
            "{}",
            task.prompt()
        );
        assert!(
            task.prompt()
                .contains("there are no dot cells in this drawing"),
            "{}",
            task.prompt()
        );
        assert!(
            task.prompt()
                .contains("only the symbol '#' for every filled answer cell"),
            "{}",
            task.prompt()
        );
        assert!(
            task.prompt().contains("composition block"),
            "{}",
            task.prompt()
        );
        assert!(
            task.prompt().contains("ink need not touch"),
            "{}",
            task.prompt()
        );
        assert!(
            !task.prompt().contains("bounding box is exactly"),
            "{}",
            task.prompt()
        );
        assert!(
            task.prompt()
                .contains("read left to right, first character leftmost"),
            "{}",
            task.prompt()
        );
        assert!(
            task.prompt()
                .contains("Glyph cell sizes in base pixels: part 0: 5 wide by 7 tall"),
            "{}",
            task.prompt()
        );
        let allowed = task.prompt().rsplit("using only ").next().unwrap();
        assert!(!allowed.contains("'-'"), "{}", task.prompt());
        // Dotted Arabic: dot symbol promised, isolated + RTL stated.
        let spec = AxesSpec::new(
            SpecSegments::Text("كتاب".to_string()),
            two_symbol("#", "-", "body_dot"),
        );
        let task = build_axes_task(&spec, 0, false).unwrap();
        assert!(task.prompt().contains("for dot cells"), "{}", task.prompt());
        assert!(
            task.prompt().contains("isolated forms"),
            "{}",
            task.prompt()
        );
        assert!(
            task.prompt().contains("read right to left"),
            "{}",
            task.prompt()
        );
        assert!(
            task.prompt().contains("part 0: 7 wide by 9 tall"),
            "{}",
            task.prompt()
        );
        // Alphabet symbol that never appears is named absent:
        // '-' ink sits on one odd row, the row rule puts the
        // symbol on even rows only.
        let spec = AxesSpec::new(
            SpecSegments::Text("-".to_string()),
            symbol_letter("#", "x", "row"),
        );
        let task = build_axes_task(&spec, 0, false).unwrap();
        assert!(
            task.prompt()
                .contains("The symbol(s) '#' do not appear among the answer's filled cells."),
            "{}",
            task.prompt()
        );
    }

    fn replace_first(rows: &[String], from: char, to: char) -> String {
        let mut done = false;
        rows.iter()
            .map(|row| {
                row.chars()
                    .map(|ch| {
                        if ch == from && !done {
                            done = true;
                            to
                        } else {
                            ch
                        }
                    })
                    .collect::<String>()
            })
            .collect::<Vec<_>>()
            .join("\n")
    }

    #[test]
    fn absent_body_dot_symbol_is_form_and_content_error() {
        // No dot ink: the configured dot symbol is not promised
        // by the prompt, so using it is a form issue per cell
        // AND a content mismatch per cell; verdict never passes.
        let spec = AxesSpec::new(
            SpecSegments::Text("STAR".to_string()),
            two_symbol("#", "-", "body_dot"),
        );
        let task = build_axes_task(&spec, 0, false).unwrap();
        let exact = task.verify_axes_answer(&task.plain_ideal_rows.join("\n"));
        assert_eq!(exact.verdict(), 1.0);
        assert!(exact.form_issues.is_empty());
        let total = exact.write.cells_total;
        assert_eq!(exact.write.cells_matching, total);

        let one = task.verify_axes_answer(&replace_first(&task.plain_ideal_rows, '#', '-'));
        assert_eq!(one.verdict(), 0.0);
        assert_eq!(one.form_issues.len(), 1, "{:?}", one.form_issues);
        assert!(one.form_issues[0].contains("symbol '-' not allowed"));
        assert_eq!(one.write.cells_matching, total - 1);
        assert!(one.write.form_score < 1.0);

        // Extra dot ink on the background is counted too (the
        // cell is kept in the measured drawing, not dropped).
        let extra = task.verify_axes_answer(&replace_first(&task.plain_ideal_rows, '.', '-'));
        assert_eq!(extra.verdict(), 0.0);
        assert_eq!(extra.form_issues.len(), 1, "{:?}", extra.form_issues);
        assert_eq!(extra.write.cells_matching, total - 1);

        // Every body cell drawn with the dot symbol: one form
        // issue and one content mismatch per filled cell.
        let n_body = task.ideal().n_filled();
        let all = task.plain_ideal_rows.join("\n").replace('#', "-");
        let all = task.verify_axes_answer(&all);
        assert_eq!(all.verdict(), 0.0);
        assert_eq!(all.form_issues.len(), n_body);
        assert_eq!(all.write.cells_matching, total - n_body);

        // The drawing entry point applies the same rule.
        let mut blocks: Vec<Block> = task.ideal().filled_cells().into_iter().cloned().collect();
        blocks[0].symbol = "-".to_string();
        let drawing = Drawing::from_cells(task.task.width, task.task.height, blocks);
        let drawn = task.verify_axes_drawing(&drawing);
        assert_eq!(drawn.verdict(), 0.0);
        assert_eq!(drawn.form_issues.len(), 1, "{:?}", drawn.form_issues);
        assert_eq!(drawn.write.cells_matching, total - 1);

        // Symmetric case: dot ink only, so the configured body
        // symbol is the absent one.
        let spec = AxesSpec::new(
            SpecSegments::Text(".".to_string()),
            two_symbol("#", "-", "body_dot"),
        );
        let task = build_axes_task(&spec, 0, false).unwrap();
        let exact = task.verify_axes_answer(&task.plain_ideal_rows.join("\n"));
        assert_eq!(exact.verdict(), 1.0);
        assert!(exact.form_issues.is_empty());
        let one = task.verify_axes_answer(&replace_first(&task.plain_ideal_rows, '-', '#'));
        assert_eq!(one.verdict(), 0.0);
        assert_eq!(one.form_issues.len(), 1, "{:?}", one.form_issues);
        assert!(one.form_issues[0].contains("symbol '#' not allowed"));
        assert_eq!(one.write.cells_matching, one.write.cells_total - 1);

        // Genuine dot ink: both symbols are allowed, so mixing
        // body and dot is a pure content error, no form issue.
        let spec = AxesSpec::new(
            SpecSegments::Text("كتاب".to_string()),
            two_symbol("#", "-", "body_dot"),
        );
        let task = build_axes_task(&spec, 0, false).unwrap();
        let exact = task.verify_axes_answer(&task.plain_ideal_rows.join("\n"));
        assert_eq!(exact.verdict(), 1.0);
        assert!(exact.form_issues.is_empty());
        for (from, to) in [('#', '-'), ('-', '#')] {
            let mixed = task.verify_axes_answer(&replace_first(&task.plain_ideal_rows, from, to));
            assert_eq!(mixed.verdict(), 0.0);
            assert!(mixed.form_issues.is_empty(), "{:?}", mixed.form_issues);
            assert_eq!(mixed.write.cells_matching, mixed.write.cells_total - 1);
        }

        // Same prompt/verifier rule for other alphabets: an
        // alphabet symbol the prompt names as absent (here '#'
        // under the row rule) is a form issue when used.
        let spec = AxesSpec::new(
            SpecSegments::Text("-".to_string()),
            symbol_letter("#", "x", "row"),
        );
        let task = build_axes_task(&spec, 0, false).unwrap();
        let exact = task.verify_axes_answer(&task.plain_ideal_rows.join("\n"));
        assert_eq!(exact.verdict(), 1.0);
        let one = task.verify_axes_answer(&replace_first(&task.plain_ideal_rows, 'x', '#'));
        assert_eq!(one.verdict(), 0.0);
        assert_eq!(one.form_issues.len(), 1, "{:?}", one.form_issues);
        assert_eq!(one.write.cells_matching, one.write.cells_total - 1);

        // Generated ideals still pass exactly, with no form
        // issue, across a seed sweep (all alphabet kinds).
        for seed in 0..60 {
            let task = generate_axes_task(seed, false).unwrap();
            let result = task.verify_axes_answer(&task.plain_ideal_rows.join("\n"));
            assert_eq!(result.verdict(), 1.0, "seed {seed}");
            assert!(result.form_issues.is_empty(), "seed {seed}");
        }
    }

    #[test]
    fn whitespace_and_malformed_inputs_are_clean_errors() {
        let alpha = || one_symbol("#");
        // Empty / whitespace-only / inkless content: clean Err,
        // never a panic from an empty ideal.
        for segments in [
            SpecSegments::Text(String::new()),
            SpecSegments::Text(" ".to_string()),
            SpecSegments::Text("   ".to_string()),
            SpecSegments::Text("\t".to_string()),
            SpecSegments::Text(" \t ".to_string()),
            SpecSegments::List(Vec::new()),
            SpecSegments::List(vec![SegmentArg::Text(String::new())]),
            SpecSegments::List(vec![SegmentArg::Text(" ".to_string())]),
            SpecSegments::List(vec![SegmentArg::Pair(
                "latin".to_string(),
                "  ".to_string(),
            )]),
            SpecSegments::List(vec![SegmentArg::Pair("latin".to_string(), String::new())]),
            SpecSegments::List(vec![SegmentArg::Pair(
                "nosuchscript".to_string(),
                "A".to_string(),
            )]),
            SpecSegments::Text("€".to_string()),
        ] {
            let spec = AxesSpec::new(segments, alpha());
            assert!(build_axes_task(&spec, 0, false).is_err(), "{spec:?}");
        }
        // Inkless content stays an error even with decorations:
        // the answer itself must contain ink.
        let mut spec = AxesSpec::new(SpecSegments::Text(" ".to_string()), alpha());
        spec.relations = vec![inside_frame("@", 1)];
        assert!(build_axes_task(&spec, 0, false).is_err());
        // A space part beside inked content is still buildable.
        let spec = AxesSpec::new(
            SpecSegments::List(vec![
                SegmentArg::Pair("latin".to_string(), " ".to_string()),
                SegmentArg::Pair("latin".to_string(), "A".to_string()),
            ]),
            alpha(),
        );
        assert!(build_axes_task(&spec, 0, false).is_ok());

        // Malformed numeric axes: clean Err, no overflow panic,
        // no giant allocation.
        let base = || AxesSpec::new(SpecSegments::Text("CAT".to_string()), alpha());
        let mut bad: Vec<AxesSpec> = Vec::new();
        for mutate in [
            (|s: &mut AxesSpec| s.scale_x = 0) as fn(&mut AxesSpec),
            |s: &mut AxesSpec| s.scale_x = -1,
            |s: &mut AxesSpec| s.scale_x = i64::MAX,
            |s: &mut AxesSpec| s.scale_y = i64::MAX,
            |s: &mut AxesSpec| s.char_spacing = -1,
            |s: &mut AxesSpec| s.char_spacing = i64::MAX,
            |s: &mut AxesSpec| s.segment_gap_cells = Some(-1),
            |s: &mut AxesSpec| s.segment_gap_cells = Some(i64::MAX),
            |s: &mut AxesSpec| s.padding = -1,
            |s: &mut AxesSpec| s.padding = i64::MAX,
            |s: &mut AxesSpec| s.width = Some(0),
            |s: &mut AxesSpec| s.width = Some(-5),
            |s: &mut AxesSpec| s.width = Some(i64::MAX),
            |s: &mut AxesSpec| s.height = Some(i64::MAX),
            |s: &mut AxesSpec| s.layout = "diagonal".to_string(),
            |s: &mut AxesSpec| s.color = "not a colour".to_string(),
            |s: &mut AxesSpec| s.relations = vec![inside_frame("@", i64::MAX)],
        ] {
            let mut spec = base();
            mutate(&mut spec);
            bad.push(spec);
        }
        // Directly-constructed malformed alphabet / relations
        // (bypassing the checked constructors) are rejected.
        let mut spec = base();
        spec.alphabet = Alphabet {
            kind: "two_symbol".to_string(),
            symbols: Vec::new(),
            pattern: "body_dot".to_string(),
            letter: String::new(),
        };
        bad.push(spec);
        let mut spec = base();
        spec.alphabet = Alphabet {
            kind: "nosuchkind".to_string(),
            symbols: vec!["#".to_string()],
            pattern: String::new(),
            letter: String::new(),
        };
        bad.push(spec);
        let mut spec = base();
        spec.relations = vec![Relation {
            kind: "parts_touching".to_string(),
            first: String::new(),
            second: String::new(),
            gap: 1,
            part_a: -1,
            part_b: 0,
        }];
        bad.push(spec);
        let mut spec = base();
        spec.relations = vec![Relation {
            kind: "nosuchrelation".to_string(),
            first: "@".to_string(),
            second: String::new(),
            gap: 1,
            part_a: 0,
            part_b: 1,
        }];
        bad.push(spec);
        for spec in &bad {
            assert!(build_axes_task(spec, 0, false).is_err(), "{spec:?}");
        }
        assert!(build_axes_task(&base(), -1, false).is_err());
        assert!(generate_axes_task(-1, false).is_err());
        assert!(distinctness_battery(-1, 0).is_err());
        assert!(distinctness_battery(1, i64::MAX).is_err());
        assert!(compose_segments(
            &SpecSegments::Text("CAT".to_string()),
            i64::MAX,
            1,
            "row",
            1,
            2
        )
        .is_err());
        assert!(auto_segments("").is_err());

        // Relation checkers on malformed contexts return false
        // instead of panicking or looping over absurd ranges.
        let rows = vec!["...".to_string(), ".#.".to_string(), "...".to_string()];
        let ctx = RelationContext {
            answer_bbox: (1, 1, 1, 1),
            segment_bboxes: vec![(1, 1, 1, 1)],
            frame_bbox: None,
            empty_char: ".".to_string(),
        };
        assert!(!parts_touching(0, 5).check(&rows, &ctx));
        assert!(!check_inside_frame(&rows, (1, 1, 1, 1), "@", i64::MAX));
        let detail = parts_touching_detail(
            &rows,
            (i64::MIN, i64::MIN, i64::MAX, i64::MAX),
            (1, 1, 1, 1),
            ".",
        );
        assert!(!detail.bbox_adjacent);

        // Whitespace-only / malformed answers score zero with
        // form issues, never panic.
        let task = build_axes_task(&base(), 0, false).unwrap();
        for answer in [
            "",
            "   ",
            "\n\n",
            " \n ",
            "€€€",
            "#",
            "####\r\n####",
            &"#".repeat(10_000),
        ] {
            let result = task.verify_axes_answer(answer);
            assert_eq!(result.verdict(), 0.0, "{answer:?}");
            assert!(!result.form_issues.is_empty(), "{answer:?}");
        }
        // Drawings of the wrong size score zero, never panic.
        for drawing in [
            Drawing::empty(1, 1),
            Drawing::empty(task.task.width + 3, task.task.height + 2),
        ] {
            let result = task.verify_axes_drawing(&drawing);
            assert_eq!(result.verdict(), 0.0);
        }
    }

    #[test]
    fn unknown_symbol_counts_as_content_mismatch() {
        // A wholly unknown symbol is kept in the measured
        // drawing under a sentinel: extra unknown ink on the
        // background is one content mismatch per cell (it used
        // to be dropped, matching every cell), substitution
        // stays exactly one, verdict never passes. Mirrors
        // semantic's unknown_symbol_counts_as_content_mismatch.
        let spec = AxesSpec::new(SpecSegments::Text("STAR".to_string()), one_symbol("#"));
        let task = build_axes_task(&spec, 0, false).unwrap();
        let exact = task.verify_axes_answer(&task.plain_ideal_rows.join("\n"));
        assert_eq!(exact.verdict(), 1.0);
        assert!(exact.form_issues.is_empty());
        let total = exact.write.cells_total;
        assert_eq!(exact.write.cells_matching, total);
        let n_filled = task.ideal().n_filled();
        let n_bg = total - n_filled;
        assert!(n_filled > 0 && n_bg > 0);

        // One extra unknown cell on the background: exactly as
        // costly in content as one extra allowed-symbol cell.
        let extra = task.verify_axes_answer(&replace_first(&task.plain_ideal_rows, '.', '?'));
        assert_eq!(extra.verdict(), 0.0);
        assert_eq!(extra.form_issues.len(), 1, "{:?}", extra.form_issues);
        assert!(extra.form_issues[0].contains("symbol '?' not allowed"));
        assert_eq!(extra.write.cells_matching, total - 1);
        assert!(extra.write.content_score < 1.0);
        let allowed_extra =
            task.verify_axes_answer(&replace_first(&task.plain_ideal_rows, '.', '#'));
        assert_eq!(allowed_extra.write.cells_matching, total - 1);

        // Substitution for body ink: one mismatch, as before.
        let sub = task.verify_axes_answer(&replace_first(&task.plain_ideal_rows, '#', '?'));
        assert_eq!(sub.verdict(), 0.0);
        assert_eq!(sub.form_issues.len(), 1, "{:?}", sub.form_issues);
        assert_eq!(sub.write.cells_matching, total - 1);

        // Unknown ink on every background cell: every such cell
        // mismatches; only the filled cells still match.
        let all_bg = task.verify_axes_answer(&task.plain_ideal_rows.join("\n").replace('.', "?"));
        assert_eq!(all_bg.verdict(), 0.0);
        assert_eq!(all_bg.form_issues.len(), n_bg);
        assert_eq!(all_bg.write.cells_matching, n_filled);

        // Every filled cell unknown: one form issue and one
        // mismatch per filled cell.
        let all_filled =
            task.verify_axes_answer(&task.plain_ideal_rows.join("\n").replace('#', "?"));
        assert_eq!(all_filled.verdict(), 0.0);
        assert_eq!(all_filled.form_issues.len(), n_filled);
        assert_eq!(all_filled.write.cells_matching, n_bg);

        // Unknown characters that are not valid engine tokens
        // at all (space, tab, canonical delimiters) and alias
        // characters that are simply not configured here all
        // count the same, extra and substituted.
        for unknown in [' ', '\t', ',', ':', ';', '|', '=', '€'] {
            for from in ['.', '#'] {
                let result =
                    task.verify_axes_answer(&replace_first(&task.plain_ideal_rows, from, unknown));
                assert_eq!(result.verdict(), 0.0, "{unknown:?} over {from:?}");
                assert_eq!(result.form_issues.len(), 1, "{unknown:?} over {from:?}");
                assert_eq!(
                    result.write.cells_matching,
                    total - 1,
                    "{unknown:?} over {from:?}"
                );
            }
        }

        // The drawing entry point already counted unknown
        // internal ink; pin it: extra and substituted.
        let bg_cell = (0..task.task.height)
            .flat_map(|y| (0..task.task.width).map(move |x| (x, y)))
            .find(|&(x, y)| task.ideal().cells[y][x].is_none())
            .unwrap();
        let mut blocks: Vec<Block> = task.ideal().filled_cells().into_iter().cloned().collect();
        blocks.push(Block::new(
            bg_cell.0,
            bg_cell.1,
            task.spec.color.clone(),
            "?".to_string(),
        ));
        let drawing = Drawing::from_cells(task.task.width, task.task.height, blocks);
        let drawn = task.verify_axes_drawing(&drawing);
        assert_eq!(drawn.verdict(), 0.0);
        assert_eq!(drawn.write.cells_matching, total - 1);

        // fg_bg: '.' itself is unknown ink there (the prompt
        // says no '.' anywhere), on background and over ink.
        let spec = AxesSpec::new(
            SpecSegments::Text("STAR".to_string()),
            two_symbol("#", "-", "fg_bg"),
        );
        let task = build_axes_task(&spec, 0, false).unwrap();
        let exact = task.verify_axes_answer(&task.plain_ideal_rows.join("\n"));
        assert_eq!(exact.verdict(), 1.0);
        assert!(exact.form_issues.is_empty());
        for from in ['-', '#'] {
            let result = task.verify_axes_answer(&replace_first(&task.plain_ideal_rows, from, '.'));
            assert_eq!(result.verdict(), 0.0, "fg_bg '.' over {from:?}");
            assert_eq!(result.form_issues.len(), 1, "{:?}", result.form_issues);
            assert_eq!(result.write.cells_matching, result.write.cells_total - 1);
        }

        // Checker and genuine body/dot: unknown over either
        // configured symbol, and on the background.
        let spec = AxesSpec::new(
            SpecSegments::Text("STAR".to_string()),
            two_symbol("#", "-", "checker"),
        );
        let task = build_axes_task(&spec, 0, false).unwrap();
        assert_eq!(
            task.verify_axes_answer(&task.plain_ideal_rows.join("\n"))
                .verdict(),
            1.0
        );
        for from in ['#', '-', '.'] {
            let result = task.verify_axes_answer(&replace_first(&task.plain_ideal_rows, from, '?'));
            assert_eq!(result.verdict(), 0.0, "checker '?' over {from:?}");
            assert_eq!(result.form_issues.len(), 1, "{:?}", result.form_issues);
            assert_eq!(result.write.cells_matching, result.write.cells_total - 1);
        }
        let spec = AxesSpec::new(
            SpecSegments::Text("كتاب".to_string()),
            two_symbol("#", "-", "body_dot"),
        );
        let task = build_axes_task(&spec, 0, false).unwrap();
        for from in ['#', '-', '.'] {
            let result = task.verify_axes_answer(&replace_first(&task.plain_ideal_rows, from, '?'));
            assert_eq!(result.verdict(), 0.0, "body_dot '?' over {from:?}");
            assert_eq!(result.form_issues.len(), 1, "{:?}", result.form_issues);
            assert_eq!(result.write.cells_matching, result.write.cells_total - 1);
        }

        // Relation decorations: unknown ink extra on the
        // background and replacing a frame cell both count.
        let mut spec = AxesSpec::new(SpecSegments::Text("CAT".to_string()), one_symbol("#"));
        spec.relations = vec![inside_frame("@", 1)];
        let task = build_axes_task(&spec, 0, false).unwrap();
        assert_eq!(
            task.verify_axes_answer(&task.plain_ideal_rows.join("\n"))
                .verdict(),
            1.0
        );
        for from in ['.', '@'] {
            let result = task.verify_axes_answer(&replace_first(&task.plain_ideal_rows, from, '?'));
            assert_eq!(result.verdict(), 0.0, "frame '?' over {from:?}");
            assert_eq!(result.form_issues.len(), 1, "{:?}", result.form_issues);
            assert_eq!(result.write.cells_matching, result.write.cells_total - 1);
        }

        // Generated tasks: one extra cell on an empty cell --
        // unknown or configured -- always costs exactly one
        // matching cell and the verdict; exact ideals pass.
        let mut checked = 0;
        for seed in 0..60 {
            let task = generate_axes_task(seed, false).unwrap();
            let exact = task.verify_axes_answer(&task.plain_ideal_rows.join("\n"));
            assert_eq!(exact.verdict(), 1.0, "seed {seed}");
            assert!(exact.form_issues.is_empty(), "seed {seed}");
            let empty = task.alphabet().empty_char().chars().next().unwrap();
            if task.plain_ideal_rows.iter().any(|row| row.contains(empty)) {
                let extra =
                    task.verify_axes_answer(&replace_first(&task.plain_ideal_rows, empty, '?'));
                assert_eq!(extra.verdict(), 0.0, "seed {seed}");
                assert_eq!(
                    extra.write.cells_matching,
                    extra.write.cells_total - 1,
                    "seed {seed}"
                );
                checked += 1;
            }
        }
        assert!(checked > 0);
    }

    #[test]
    fn unrepresentable_symbols_rejected_at_construction() {
        // '.' (the empty-cell marker), space and other
        // whitespace, empty and multi-character symbols can
        // never be drawn as one plain cell, so construction
        // rejects them in every symbol position -- body, dot,
        // checker, fg, bg, symbol_letter symbol and letter,
        // and every relation symbol -- with a clean Err, never
        // a panic or an unreadable task.
        for bad in [
            ".", " ", "\t", "\n", "\r", "ab", "", "eq", "\u{a0}", "\u{2003}",
        ] {
            assert!(try_one_symbol(bad).is_err(), "one {bad:?}");
            assert!(
                try_two_symbol(bad, "-", "body_dot").is_err(),
                "body {bad:?}"
            );
            assert!(try_two_symbol("#", bad, "body_dot").is_err(), "dot {bad:?}");
            assert!(
                try_two_symbol(bad, "-", "checker").is_err(),
                "checker {bad:?}"
            );
            assert!(
                try_two_symbol("#", bad, "checker").is_err(),
                "checker {bad:?}"
            );
            assert!(try_two_symbol(bad, "-", "fg_bg").is_err(), "fg {bad:?}");
            assert!(try_two_symbol("#", bad, "fg_bg").is_err(), "bg {bad:?}");
            assert!(
                try_symbol_letter(bad, "x", "parity").is_err(),
                "symbol {bad:?}"
            );
            assert!(
                try_symbol_letter("#", bad, "parity").is_err(),
                "letter {bad:?}"
            );
            assert!(try_between_columns(bad, "@").is_err(), "between {bad:?}");
            assert!(try_between_columns("@", bad).is_err(), "between {bad:?}");
            assert!(try_between_rows(bad, "@").is_err(), "between rows {bad:?}");
            assert!(try_inside_frame(bad, 1).is_err(), "frame {bad:?}");
            assert!(
                try_letter_beside_symbol(bad, "@").is_err(),
                "beside letter {bad:?}"
            );
            assert!(
                try_letter_beside_symbol("x", bad).is_err(),
                "beside symbol {bad:?}"
            );
        }
        // The error names the actual problem.
        assert!(try_one_symbol(".")
            .unwrap_err()
            .contains("empty-cell marker"));
        assert!(try_two_symbol("#", ".", "body_dot")
            .unwrap_err()
            .contains("empty-cell marker"));
        assert!(try_one_symbol("ab")
            .unwrap_err()
            .contains("not one character"));
        assert!(try_one_symbol(" ").unwrap_err().contains("whitespace"));

        // Directly-constructed alphabets/relations bypassing
        // the checked constructors are re-validated at build:
        // clean Err, no panic, no unreadable task.
        let base = || AxesSpec::new(SpecSegments::Text("STAR".to_string()), one_symbol("#"));
        for bad in [".", " ", "ab", "\t"] {
            for alphabet in [
                Alphabet {
                    kind: "one_symbol".to_string(),
                    symbols: vec![bad.to_string()],
                    pattern: String::new(),
                    letter: String::new(),
                },
                Alphabet {
                    kind: "two_symbol".to_string(),
                    symbols: vec!["#".to_string(), bad.to_string()],
                    pattern: "checker".to_string(),
                    letter: String::new(),
                },
                Alphabet {
                    kind: "two_symbol".to_string(),
                    symbols: vec!["#".to_string(), bad.to_string()],
                    pattern: "fg_bg".to_string(),
                    letter: String::new(),
                },
                Alphabet {
                    kind: "symbol_letter".to_string(),
                    symbols: vec!["#".to_string()],
                    pattern: "parity".to_string(),
                    letter: bad.to_string(),
                },
            ] {
                let mut spec = base();
                spec.alphabet = alphabet;
                assert!(build_axes_task(&spec, 0, false).is_err(), "{spec:?}");
            }
            for relation in [
                Relation {
                    kind: "inside_frame".to_string(),
                    first: bad.to_string(),
                    second: String::new(),
                    gap: 1,
                    part_a: 0,
                    part_b: 1,
                },
                Relation {
                    kind: "between_columns".to_string(),
                    first: bad.to_string(),
                    second: "@".to_string(),
                    gap: 1,
                    part_a: 0,
                    part_b: 1,
                },
            ] {
                let mut spec = base();
                spec.relations = vec![relation];
                assert!(build_axes_task(&spec, 0, false).is_err(), "{spec:?}");
            }
        }

        // Representable symbols still build and their exact
        // ideal passes clean, including the aliased delimiter
        // characters and a multi-byte single character.
        for alphabet in [
            one_symbol("="),
            one_symbol(","),
            one_symbol(":"),
            one_symbol(";"),
            one_symbol("|"),
            one_symbol("🙂"),
            two_symbol("=", "|", "checker"),
            two_symbol("#", "=", "fg_bg"),
            two_symbol("=", "-", "body_dot"),
            symbol_letter("#", "x", "parity"),
        ] {
            let spec = AxesSpec::new(SpecSegments::Text("STAR".to_string()), alphabet);
            let task = build_axes_task(&spec, 0, false).unwrap();
            let exact = task.verify_axes_answer(&task.plain_ideal_rows.join("\n"));
            assert_eq!(exact.verdict(), 1.0, "{spec:?}");
            assert!(exact.form_issues.is_empty(), "{spec:?}");
        }
    }

    #[test]
    fn forced_grid_never_clips() {
        let mut spec = AxesSpec::new(SpecSegments::Text("CAT".to_string()), one_symbol("#"));
        spec.width = Some(4);
        spec.height = Some(4);
        assert!(build_axes_task(&spec, 0, false)
            .unwrap_err()
            .contains("refusing to clip"));
    }

    #[test]
    fn builtin_replace_duplicate_key_and_corrupt_verify_rejected() {
        // Builtin glyph tables cannot be redefined, and a
        // repeated glyph key cannot silently keep the last
        // bitmap (2026-12-20 audit).
        let fake = vec![("0".to_string(), vec!["#".to_string()])];
        assert!(register_script("digits", &fake, false, true)
            .unwrap_err()
            .contains("cannot be replaced"));
        assert!(get_script("digits").unwrap().contains("7"));
        let dup = vec![
            ("α".to_string(), vec!["#".to_string()]),
            ("α".to_string(), vec!["##".to_string()]),
        ];
        assert!(register_script("testdupkey", &dup, false, false)
            .unwrap_err()
            .contains("repeated"));
        assert!(distinctness_battery(100_001, 0).is_err());
        // Hand-mutated colour/token/grid score zero, no panic.
        let spec = AxesSpec::new(SpecSegments::Text("STAR".to_string()), one_symbol("#"));
        let mut task = build_axes_task(&spec, 0, false).unwrap();
        let answer = task.plain_ideal_rows.join("\n");
        task.spec.color = "bad color!".to_string();
        assert_eq!(task.verify_axes_answer(&answer).verdict(), 0.0);
        task.spec.color = "red".to_string();
        task.internal_by_plain[0].1 = String::new();
        assert_eq!(task.verify_axes_answer(&answer).verdict(), 0.0);
        task.task.width = 0;
        assert_eq!(task.verify_axes_answer(&answer).verdict(), 0.0);
    }

    fn nested_fnv(s: &str) -> (usize, u64) {
        let mut h: u64 = 14695981039346656037;
        for b in s.bytes() {
            h ^= b as u64;
            h = h.wrapping_mul(1099511628211);
        }
        (s.len(), h)
    }

    fn nested_bare(s: &str) -> usize {
        s.matches("NaN").count() + s.matches("inf").count()
    }

    fn nested_valid_write() -> WriteResult {
        WriteResult {
            result: 0.5,
            all_satisfied: false,
            test_a: Some(100.0),
            test_b: None,
            rule_results: Vec::new(),
            form_issues: vec!["gap".to_string()],
            n_filled: 3,
            reference_size: 4,
            verdict: 0.0,
            rules_satisfied: 1,
            rules_total: 2,
            contentful_rules_satisfied: 1,
            cells_matching: 5,
            cells_total: 6,
            content_score: 0.75,
            content_cells_matching: 3,
            content_cells_total: 4,
            form_score: 0.25,
            form_issue_count: 1,
        }
    }

    fn nested_valid_diagnostics() -> AxesDiagnostics {
        AxesDiagnostics {
            content_score: 0.5,
            segment_scores: vec![0.25, 1.0],
            scripts: vec!["latin".to_string()],
            alphabet_symbol_accuracy: 0.75,
            scale_x: 2,
            scale_y: 3,
            layout: "row".to_string(),
            answer_ink_bbox: Some((0, 0, 1, 1)),
            ideal_ink_bbox: (0, 0, 2, 2),
            ink_bbox_exact: false,
            relations: vec![("above".to_string(), true)],
            all_relations_satisfied: true,
        }
    }

    #[test]
    fn nested_json_nan_axes_corrupt_floats() {
        for v in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, 1e308, -1e308] {
            let mut d = nested_valid_diagnostics();
            d.content_score = v;
            d.segment_scores = vec![v, v, v];
            d.alphabet_symbol_accuracy = v;
            let json = d.to_json();
            eprintln!(
                "axes-diag v={v} bare={} nulls={}",
                nested_bare(&json),
                json.matches("null").count()
            );
            assert_eq!(nested_bare(&json), 0, "{json}");
            assert_eq!(
                json.matches("null").count(),
                if v.is_finite() { 0 } else { 5 },
                "{json}"
            );

            let mut w = nested_valid_write();
            w.result = v;
            w.verdict = v;
            w.test_a = Some(v);
            w.test_b = Some(v);
            w.content_score = v;
            w.form_score = v;
            let result = AxesResult {
                write: w,
                relation_results: vec![true, false],
                diagnostics: d,
                form_issues: Vec::new(),
            };
            let json = result.to_json();
            eprintln!(
                "axes-result v={v} bare={} nulls={}",
                nested_bare(&json),
                json.matches("null").count()
            );
            assert_eq!(nested_bare(&json), 0, "{json}");
            // verdict duplicate + 5 diagnostics + 8 nested write.
            assert_eq!(
                json.matches("null").count(),
                if v.is_finite() { 0 } else { 14 },
                "{json}"
            );
        }
    }

    #[test]
    fn nested_json_valid_fingerprint() {
        let result = AxesResult {
            write: nested_valid_write(),
            relation_results: vec![true, false],
            diagnostics: nested_valid_diagnostics(),
            form_issues: Vec::new(),
        };
        let json = result.to_json();
        assert_eq!(
            nested_fnv(&json),
            (966, 0x42e88a531ceb6adf),
            "actual fingerprint for {json}"
        );
    }
}
