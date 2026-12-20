//! Compositional semantic generator: port of
//! `engine/compositional.py`.
//!
//! ONE grid holding several parts mixed together -- single letter
//! (Latin/Arabic), word, number, arithmetic fragment (its computed
//! answer is drawn, never stated), short multi-word text, symbol
//! motif -- placed with spatial relations (above / below / left /
//! right / beside / touching / between / inside a frame /
//! interleaved rows / shared border / overlapping bounding boxes
//! with non-colliding ink / connected). The prompt states the WHOLE
//! composition request; it never states a computed answer
//! (leak-checked).
//!
//! JOINT VERIFICATION: headline verdict is joint -- one part wrong
//! means verdict 0. Per-part diagnostics are reported alongside,
//! never as separate scores. Uniqueness: engine-private constraints
//! pin the whole grid cell for cell, certified by `prove_unique`;
//! `unique=true` only when certification ran and passed.
//!
//! Seed variety: seed space unbounded; fixed-parameter corners DO
//! collide (pigeonhole) -- distinctness is measured
//! (`measure_distinctness`), not asserted. RNG draw order mirrors
//! Python exactly (`pyrng::PyRandom`), including `rng.choices`
//! weights and every retry redraw.

use crate::custom::{
    exclusion_cover_rules, internal_token, py_isspace, py_repr_tuple, py_strip, sha256_hex,
    spell_number, JsonValue,
};
use crate::semantic::{arabic_glyphs, compose_text, glyph_rows};
use engine_core::blocks::{is_valid_token, Block, Drawing};
use engine_core::program::{Rule, Task};
use engine_core::py_repr_str;
use engine_core::pyrng::PyRandom;
use engine_uniqueness::propagate::prove_unique;
use engine_verify::verify::{verify_drawing, WriteResult};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

/// Kinds.
pub const KINDS: [&str; 6] = ["letter", "word", "number", "arithmetic", "text", "motif"];
/// Relations.
pub const RELATIONS: [&str; 12] = [
    "above",
    "below",
    "left",
    "right",
    "beside",
    "touching",
    "between",
    "inside_frame",
    "interleaved",
    "shared_border",
    "overlap_bbox",
    "connected",
];
/// Languages.
pub const LANGUAGES: [&str; 3] = ["en", "de", "ar"];
/// Motifs.
pub const MOTIFS: [&str; 6] = [
    "frame", "diamond", "cross", "checker", "triangle", "stripes",
];

/// Words English.
pub const WORDS_EN: [&str; 19] = [
    "HELLO", "WORLD", "ENGINE", "SYMBOL", "PATTERN", "LOGIC", "MIND", "STAR", "MOON", "RIVER",
    "LIGHT", "STONE", "OCEAN", "BRIDGE", "GARDEN", "SIGNAL", "MIRROR", "SPIRAL", "VECTOR",
];
/// Words German.
pub const WORDS_DE: [&str; 18] = [
    "WASSER", "SONNE", "MOND", "STERN", "LICHT", "HAUS", "BAUM", "WEG", "ZEIT", "WORT", "BILD",
    "RAUM", "ZAHL", "WELT", "GEIST", "FORM", "LINIE", "KREIS",
];
/// Words Arabic.
pub const WORDS_AR: [&str; 14] = [
    "سلام", "كتاب", "نور", "شمس", "قمر", "باب", "دار", "علم", "كلام", "يوسف", "محمد", "حلم", "بحر",
    "ليل",
];
/// Texts English.
pub const TEXTS_EN: [&str; 6] = [
    "HELLO WORLD",
    "MIND AND LOGIC",
    "DRAW THE STAR",
    "SYMBOL AND PATTERN",
    "LIGHT OVER RIVER",
    "THE ENGINE THINKS",
];
/// Texts German.
pub const TEXTS_DE: [&str; 4] = [
    "SONNE UND MOND",
    "WORT UND BILD",
    "LICHT UND ZEIT",
    "DER WEG IST LANG",
];
/// Texts Arabic.
pub const TEXTS_AR: [&str; 4] = ["سلام نور", "كتاب علم", "شمس قمر", "نور بحر"];

/// Words.
pub fn words() -> Vec<&'static str> {
    WORDS_EN
        .iter()
        .chain(&WORDS_DE)
        .chain(&WORDS_AR)
        .cloned()
        .collect()
}
/// Texts.
pub fn texts() -> Vec<&'static str> {
    TEXTS_EN
        .iter()
        .chain(&TEXTS_DE)
        .chain(&TEXTS_AR)
        .cloned()
        .collect()
}
fn words_by_language(lang: &str) -> &'static [&'static str] {
    match lang {
        "en" => &WORDS_EN,
        "de" => &WORDS_DE,
        _ => &WORDS_AR,
    }
}
fn texts_by_language(lang: &str) -> &'static [&'static str] {
    match lang {
        "en" => &TEXTS_EN,
        "de" => &TEXTS_DE,
        _ => &TEXTS_AR,
    }
}
fn language_name(lang: &str) -> &'static str {
    match lang {
        "en" => "English",
        "de" => "German",
        "ar" => "Arabic",
        _ => "",
    }
}
/// Latin letters.
pub const LATIN_LETTERS: [&str; 26] = [
    "A", "B", "C", "D", "E", "F", "G", "H", "I", "J", "K", "L", "M", "N", "O", "P", "Q", "R", "S",
    "T", "U", "V", "W", "X", "Y", "Z",
];
/// Symbol palette.
pub const SYMBOL_PALETTE: [&str; 10] = ["#", "+", "*", "@", "%", "=", "~", "/", "o", "-"];

/// Input-size bounds for malformed-spec handling, mirroring
/// axes/custom: absurd grids, paddings, part counts, motif
/// sizes or text lengths are clean errors, never overflow
/// panics or giant allocations. Generated tasks stay far
/// below every bound (at most five parts, grids under
/// roughly 100x70).
const MAX_GRID_DIM: i64 = 10_000;
const MAX_GRID_CELLS: i64 = 1_000_000;
const MAX_PARTS: usize = 256;
const MAX_TEXT_CHARS: usize = 10_000;

fn validate_symbol(symbol: &str, what: &str) -> Result<String, String> {
    if symbol.chars().count() != 1 || symbol == "." || symbol.chars().any(py_isspace) {
        return Err(format!(
            "{what} must be one non-'.' character, got {}",
            py_repr_str(symbol)
        ));
    }
    internal_token(symbol)?;
    Ok(symbol.to_string())
}

// ---------------------------------------------------------------------------
// Part specification / placement
// ---------------------------------------------------------------------------

/// One requested part (Python `PartSpec`).
#[derive(Clone, Debug, PartialEq)]
pub struct PartSpec {
    /// Kind tag.
    pub kind: String,
    /// Text.
    pub text: Option<String>,
    /// First operand.
    pub a: Option<i64>,
    /// Second operand.
    pub b: Option<i64>,
    /// Operator.
    pub op: String,
    /// Motif tag.
    pub motif: Option<String>,
    /// Grid width in cells.
    pub width: Option<i64>,
    /// Grid height in cells.
    pub height: Option<i64>,
    /// Spatial relation tag.
    pub relation: Option<String>,
    /// Anchor part index.
    pub anchor: Option<i64>,
    /// Second anchor part index.
    pub anchor2: Option<i64>,
    /// Language tag.
    pub language: Option<String>,
    /// Drawing symbol.
    pub symbol: String,
    /// Dot symbol, when the glyph has dots.
    pub dot_symbol: Option<String>,
    /// Glyph scale factor.
    pub scale: i64,
}

impl PartSpec {
    /// Construct a new value.
    pub fn new(kind: &str) -> Self {
        PartSpec {
            kind: kind.to_string(),
            text: None,
            a: None,
            b: None,
            op: "+".into(),
            motif: None,
            width: None,
            height: None,
            relation: None,
            anchor: None,
            anchor2: None,
            language: None,
            symbol: "#".into(),
            dot_symbol: None,
            scale: 1,
        }
    }

    /// Python `PartSpec.from_dict` (JSON object form).
    pub fn from_dict(spec: &JsonValue) -> Result<PartSpec, String> {
        let pairs = match spec {
            JsonValue::Obj(p) => p,
            other => {
                return Err(format!(
                    "part spec must be a dict or PartSpec, got {}",
                    other.type_name()
                ))
            }
        };
        const FIELDS: [&str; 16] = [
            "kind",
            "text",
            "a",
            "b",
            "op",
            "motif",
            "width",
            "height",
            "relation",
            "anchor",
            "anchor2",
            "language",
            "symbol",
            "dot_symbol",
            "scale",
            "value",
        ];
        let mut unknown: Vec<String> = Vec::new();
        for (k, _) in pairs {
            if !FIELDS.contains(&k.as_str()) && !unknown.contains(k) {
                unknown.push(k.clone());
            }
        }
        unknown.sort();
        if !unknown.is_empty() {
            return Err(format!(
                "unknown part fields: {}",
                engine_core::py_repr_str_list(&unknown)
            ));
        }
        let get_str = |key: &str| -> Result<Option<String>, String> {
            match spec.get(key) {
                None | Some(JsonValue::Null) => Ok(None),
                Some(JsonValue::Str(s)) => Ok(Some(s.clone())),
                Some(other) => Err(format!(
                    "part field {key} must be a string, got {}",
                    other.py_repr()
                )),
            }
        };
        let get_int = |key: &str| -> Result<Option<i64>, String> {
            match spec.get(key) {
                None | Some(JsonValue::Null) => Ok(None),
                Some(v) => v.as_i64().map(Some).ok_or_else(|| {
                    format!("part field {key} must be an integer, got {}", v.py_repr())
                }),
            }
        };
        let mut text = get_str("text")?;
        if let Some(value) = spec.get("value") {
            if text.is_some() {
                return Err("part has both 'value' and 'text'".into());
            }
            text = Some(match value {
                JsonValue::Str(s) => s.clone(),
                JsonValue::Bool(b) => if *b { "True" } else { "False" }.into(),
                JsonValue::Null => "None".into(),
                other => other.py_repr(),
            });
        }
        let kind = get_str("kind")?.ok_or_else(|| "part spec is missing kind".to_string())?;
        let mut out = PartSpec::new(&kind);
        out.text = text;
        out.a = get_int("a")?;
        out.b = get_int("b")?;
        if let Some(op) = get_str("op")? {
            out.op = op;
        }
        out.motif = get_str("motif")?;
        out.width = get_int("width")?;
        out.height = get_int("height")?;
        out.relation = get_str("relation")?;
        out.anchor = get_int("anchor")?;
        out.anchor2 = get_int("anchor2")?;
        out.language = get_str("language")?;
        if let Some(sym) = get_str("symbol")? {
            out.symbol = sym;
        }
        out.dot_symbol = get_str("dot_symbol")?;
        if let Some(scale) = get_int("scale")? {
            out.scale = scale;
        }
        Ok(out)
    }
}

type BBox = (i64, i64, i64, i64);

/// A part placed in the composition grid.
#[derive(Clone, Debug, PartialEq)]
pub struct PlacedPart {
    /// Index.
    pub index: usize,
    /// Kind tag.
    pub kind: String,
    /// Request text.
    pub request: String,
    /// Correct answer text (engine-private; never in the prompt).
    pub answer_text: Option<String>,
    /// Spatial relation tag.
    pub relation: Option<String>,
    /// Anchor part index.
    pub anchor: Option<i64>,
    /// Drawing symbol.
    pub symbol: String,
    /// Configured dot symbol. It may be set even when the part
    /// has no dot ink; the prompt promises it only when the
    /// part really has dot ink, and verification accepts it
    /// only then (2026-12-20 fixes).
    pub dot_symbol: Option<String>,
    /// Internal (non-plain) symbol token.
    pub internal_symbol: String,
    /// Internal dot token, when present.
    pub internal_dot: Option<String>,
    /// Inclusive bounding box (x0, y0, x1, y1).
    pub bbox: BBox,
    /// Inner bounding box (inclusive).
    pub inner_bbox: Option<BBox>,
    /// Second anchor part index.
    pub anchor2: Option<i64>,
    /// Language tag.
    pub language: Option<String>,
    /// (x, y) -> internal symbol token.
    pub ink: BTreeMap<(i64, i64), String>,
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

/// Per-part diagnostic ONLY -- never a separate task score.
#[derive(Clone, Debug, PartialEq)]
pub struct PartDiagnostic {
    /// Index.
    pub index: usize,
    /// Kind tag.
    pub kind: String,
    /// Whether the answer is correct.
    pub correct: bool,
    /// Ink cells matching.
    pub ink_matching: usize,
    /// Total ink cells.
    pub ink_total: usize,
    /// Cells matching the ideal.
    pub cells_matching: usize,
    /// Total cells.
    pub cells_total: usize,
    /// Error cells.
    pub error_cells: usize,
}
impl PartDiagnostic {
    /// Error rate.
    pub fn error_rate(&self) -> f64 {
        if self.cells_total > 0 {
            self.error_cells as f64 / self.cells_total as f64
        } else {
            0.0
        }
    }
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        format!(
            "{{\"index\": {}, \"kind\": {}, \"correct\": {}, \"ink_matching\": {}, \"ink_total\": {}, \"cells_matching\": {}, \"cells_total\": {}, \"error_cells\": {}, \"error_rate\": {}}}",
            self.index,
            engine_core::json_str(&self.kind),
            self.correct,
            self.ink_matching,
            self.ink_total,
            self.cells_matching,
            self.cells_total,
            self.error_cells,
            json_f64(self.error_rate())
        )
    }
}

/// Joint result: headline verdict on the WHOLE composition, plus
/// per-part diagnostics.
#[derive(Clone, Debug)]
pub struct CompositionalResult {
    /// WRITE verification result.
    pub write: WriteResult,
    /// Per-part records.
    pub per_part: Vec<PartDiagnostic>,
    /// Form issues found in the answer.
    pub form_issues: Vec<String>,
}
impl CompositionalResult {
    /// Binary verdict.
    pub fn verdict(&self) -> f64 {
        self.write.verdict
    }
    /// Content score.
    pub fn content_score(&self) -> f64 {
        self.write.content_score
    }
    /// Form score.
    pub fn form_score(&self) -> f64 {
        self.write.form_score
    }
    /// Error rate.
    pub fn error_rate(&self) -> f64 {
        self.write.content_error_rate()
    }
    /// Parts that are wrong.
    pub fn wrong_parts(&self) -> Vec<usize> {
        self.per_part
            .iter()
            .filter(|d| !d.correct)
            .map(|d| d.index)
            .collect()
    }
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let wrong: Vec<String> = self.wrong_parts().iter().map(|i| i.to_string()).collect();
        let per_part: Vec<String> = self.per_part.iter().map(|d| d.to_json()).collect();
        let issues: Vec<String> = self
            .form_issues
            .iter()
            .map(|s| engine_core::json_str(s))
            .collect();
        format!(
            "{{\"verdict\": {}, \"content_score\": {}, \"form_score\": {}, \"error_rate\": {}, \"wrong_parts\": [{}], \"per_part\": [{}], \"form_issues\": [{}], \"write\": {}}}",
            json_f64(self.verdict()),
            json_f64(self.content_score()),
            json_f64(self.form_score()),
            json_f64(self.error_rate()),
            wrong.join(", "),
            per_part.join(", "),
            issues.join(", "),
            self.write.to_json()
        )
    }
}

// ---------------------------------------------------------------------------
// Part ink construction
// ---------------------------------------------------------------------------

fn motif_ink(motif: &str, w: i64, h: i64) -> Result<BTreeMap<(i64, i64), char>, String> {
    if !MOTIFS.contains(&motif) {
        return Err(format!(
            "unknown motif {} (use {})",
            py_repr_str(motif),
            py_repr_tuple(&MOTIFS)
        ));
    }
    if w < 3 || h < 3 {
        return Err(format!("motif needs width,height >= 3, got {w}x{h}"));
    }
    if w > MAX_GRID_DIM
        || h > MAX_GRID_DIM
        || w.checked_mul(h).is_none_or(|cells| cells > MAX_GRID_CELLS)
    {
        return Err(format!("motif size {w}x{h} is too large"));
    }
    let mut ink = BTreeMap::new();
    for y in 0..h {
        for x in 0..w {
            let on = match motif {
                "frame" => x == 0 || x == w - 1 || y == 0 || y == h - 1,
                "diamond" => {
                    let (cx, cy) = ((w - 1) as f64 / 2.0, (h - 1) as f64 / 2.0);
                    (((x as f64 - cx).abs() / cx.max(1.0) + (y as f64 - cy).abs() / cy.max(1.0))
                        - 1.0)
                        .abs()
                        < 0.34
                }
                "cross" => x == w / 2 || y == h / 2,
                "checker" => (x + y) % 2 == 0,
                "triangle" => {
                    y == h - 1
                        || x == (w - 1) * y / (h - 1).max(1)
                        || x == (w - 1) - (w - 1) * y / (h - 1).max(1)
                }
                _ => y % 2 == 0, // stripes
            };
            if on {
                ink.insert((x, y), '#');
            }
        }
    }
    if ink.is_empty() {
        return Err(format!(
            "motif {} at {w}x{h} has no ink",
            py_repr_str(motif)
        ));
    }
    Ok(ink)
}

fn is_arabic_char(ch: char) -> bool {
    arabic_glyphs().iter().any(|c| c.starts_with(ch))
}

/// (local ink by ink-class, width, height, answer text, request).
type PartInk = (BTreeMap<(i64, i64), char>, i64, i64, Option<String>, String);

/// Validate a spec; return (local ink by ink-class, w, h,
/// answer_text, request sentence without placement).
fn part_local_ink(spec: &PartSpec) -> Result<PartInk, String> {
    if !KINDS.contains(&spec.kind.as_str()) {
        return Err(format!(
            "unknown kind {} (use {})",
            py_repr_str(&spec.kind),
            py_repr_tuple(&KINDS)
        ));
    }
    if spec.scale < 1 {
        return Err(format!("scale must be an integer >= 1, got {}", spec.scale));
    }
    if let Some(lang) = &spec.language {
        if !LANGUAGES.contains(&lang.as_str()) {
            return Err(format!(
                "unknown language {} (use {})",
                py_repr_str(lang),
                py_repr_tuple(&LANGUAGES)
            ));
        }
    }
    validate_symbol(&spec.symbol, "symbol")?;
    if let Some(dot) = &spec.dot_symbol {
        validate_symbol(dot, "dot_symbol")?;
        if *dot == spec.symbol {
            return Err("dot_symbol must differ from symbol".into());
        }
    }
    // Fields a kind does not use must not be set: silently
    // ignoring e.g. a word part's width/height/motif or an
    // arithmetic part's language would build a task different
    // from the spec supplied. (`op` defaults to "+", so only a
    // non-default op is evidence of a stray field; motif scale
    // is stated in the prompt as not applying, so it stays.)
    let stray = |what: &str| -> String { format!("{} part does not take {what}", spec.kind) };
    match spec.kind.as_str() {
        "motif" => {
            if spec.b.is_some() {
                return Err(stray("b"));
            }
            if spec.language.is_some() {
                return Err(stray("language"));
            }
            if spec.op != "+" {
                return Err(stray("op"));
            }
        }
        "arithmetic" => {
            for (set, what) in [
                (spec.motif.is_some(), "motif"),
                (spec.width.is_some(), "width"),
                (spec.height.is_some(), "height"),
                (spec.language.is_some(), "language"),
            ] {
                if set {
                    return Err(stray(what));
                }
            }
        }
        _ => {
            for (set, what) in [
                (spec.a.is_some(), "a"),
                (spec.b.is_some(), "b"),
                (spec.motif.is_some(), "motif"),
                (spec.width.is_some(), "width"),
                (spec.height.is_some(), "height"),
            ] {
                if set {
                    return Err(stray(what));
                }
            }
            if spec.op != "+" {
                return Err(stray("op"));
            }
            if spec.kind == "number" && spec.language.is_some() {
                return Err(stray("language"));
            }
        }
    }
    if spec.kind == "motif" {
        if spec.text.is_some() || spec.a.is_some() {
            return Err("motif part takes motif/width/height, not text/arithmetic fields".into());
        }
        let motif = spec.motif.clone().unwrap_or_else(|| "frame".into());
        let w = spec.width.unwrap_or(15);
        let h = spec.height.unwrap_or(9);
        let ink = motif_ink(&motif, w, h)?;
        return Ok((ink, w, h, None, format!("draw a {motif} motif")));
    }
    if spec.kind == "arithmetic" {
        if spec.text.is_some() {
            return Err(
                "arithmetic part takes a/b/op, not text (the answer is computed, not given)".into(),
            );
        }
        let (Some(a), Some(b)) = (spec.a, spec.b) else {
            return Err("arithmetic part needs both a and b".into());
        };
        let result = match spec.op.as_str() {
            "+" => a.checked_add(b),
            "-" => a.checked_sub(b),
            "*" => a.checked_mul(b),
            other => {
                return Err(format!(
                    "unsupported op {} (use +, -, *)",
                    py_repr_str(other)
                ))
            }
        }
        .ok_or_else(|| format!("arithmetic result of {a} {} {b} overflows", spec.op))?;
        if result < 0 {
            return Err("negative arithmetic result is unsupported; choose other operands".into());
        }
        let answer = result.to_string();
        let (cells, cw, ch) = compose_text(&answer, spec.scale as usize, 1)?;
        let ink: BTreeMap<(i64, i64), char> = cells
            .into_iter()
            .map(|((x, y), c)| ((x as i64, y as i64), c))
            .collect();
        return Ok((
            ink,
            cw as i64,
            ch as i64,
            Some(answer),
            format!("compute {a} {} {b} and draw the result", spec.op),
        ));
    }
    // letter / word / number / text
    let text = match &spec.text {
        Some(t) if !t.is_empty() => t.clone(),
        _ => return Err(format!("{} part needs non-empty text", spec.kind)),
    };
    if text.chars().count() > MAX_TEXT_CHARS {
        return Err(format!(
            "{} part text exceeds {MAX_TEXT_CHARS} characters",
            spec.kind
        ));
    }
    if spec.kind == "letter" && text.chars().count() != 1 {
        return Err(format!(
            "letter part needs exactly one character, got {}",
            py_repr_str(&text)
        ));
    }
    if spec.kind == "word" && (text.contains(' ') || text.chars().count() < 2) {
        return Err(format!(
            "word part needs one word of length >= 2, got {}",
            py_repr_str(&text)
        ));
    }
    if spec.kind == "text" && !py_strip(&text).contains(' ') {
        return Err(format!(
            "text part needs a multi-word fragment, got {}",
            py_repr_str(&text)
        ));
    }
    if spec.kind == "number" && !text.chars().all(|c| c.is_numeric() && !c.is_alphabetic()) {
        return Err(format!(
            "number part needs digits only, got {}",
            py_repr_str(&text)
        ));
    }
    for ch in text.chars() {
        glyph_rows(&ch.to_string())?;
    }
    if spec.language.as_deref() == Some("ar") && !text.chars().any(is_arabic_char) {
        return Err(format!(
            "language='ar' but text {} has no Arabic glyph",
            py_repr_str(&text)
        ));
    }
    if matches!(spec.language.as_deref(), Some("en") | Some("de"))
        && text.chars().any(is_arabic_char)
    {
        return Err(format!(
            "language={} but text {} contains Arabic glyphs",
            py_repr_str(spec.language.as_deref().unwrap()),
            py_repr_str(&text)
        ));
    }
    let (cells, cw, chh) = compose_text(&text, spec.scale as usize, 1)?;
    let ink: BTreeMap<(i64, i64), char> = cells
        .into_iter()
        .map(|((x, y), c)| ((x as i64, y as i64), c))
        .collect();
    let lang = language_name(spec.language.as_deref().unwrap_or(""));
    let lang = if lang.is_empty() {
        String::new()
    } else {
        format!("{lang} ")
    };
    let req = match spec.kind.as_str() {
        "letter" => {
            let script = if text.chars().any(is_arabic_char) {
                "Arabic"
            } else {
                "Latin"
            };
            let prefix = if lang.is_empty() {
                format!("{script} ")
            } else {
                lang.clone()
            };
            let mut r = format!("draw the {prefix}letter {}", py_repr_str(&text));
            if text.chars().any(is_arabic_char) {
                r += " in its isolated form";
            }
            r
        }
        "number" => format!("draw the number {text}"),
        "word" => {
            format!("draw the {lang}word {} as glyphs", py_repr_str(&text))
        }
        _ => format!("draw the {lang}text {} as glyphs", py_repr_str(&text)),
    };
    if ink.is_empty() {
        // E.g. a letter part whose text is a space: the part
        // would occupy a block with no ink, and a composition
        // of only such parts an empty ideal (which panicked in
        // task construction). Clean error, as in axes.
        return Err(format!(
            "{} part text {} contains no ink",
            spec.kind,
            py_repr_str(&text)
        ));
    }
    Ok((ink, cw as i64, chh as i64, Some(text), req))
}

// ---------------------------------------------------------------------------
// Layout
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct Placed {
    spec: PartSpec,
    ink: BTreeMap<(i64, i64), char>,
    bbox: BBox,
    inner_bbox: Option<BBox>,
    answer_text: Option<String>,
    request: String,
    frame_ink: BTreeMap<(i64, i64), char>,
}

fn shift(placed: &mut [Placed], dx: i64, dy: i64) {
    for p in placed.iter_mut() {
        p.ink = p
            .ink
            .iter()
            .map(|((x, y), v)| ((x + dx, y + dy), *v))
            .collect();
        p.frame_ink = p
            .frame_ink
            .iter()
            .map(|((x, y), v)| ((x + dx, y + dy), *v))
            .collect();
        let (x0, y0, x1, y1) = p.bbox;
        p.bbox = (x0 + dx, y0 + dy, x1 + dx, y1 + dy);
        if let Some((a, b, c, d)) = p.inner_bbox {
            p.inner_bbox = Some((a + dx, b + dy, c + dx, d + dy));
        }
    }
}

fn collides(placed: &[Placed], ink: &BTreeMap<(i64, i64), char>) -> bool {
    let mut taken: BTreeSet<(i64, i64)> = BTreeSet::new();
    for p in placed {
        taken.extend(p.ink.keys().cloned());
        taken.extend(p.frame_ink.keys().cloned());
    }
    ink.keys().any(|k| taken.contains(k))
}

fn place(specs: &[PartSpec], gap: i64) -> Result<Vec<Placed>, String> {
    let mut placed: Vec<Placed> = Vec::new();
    for (i, spec0) in specs.iter().enumerate() {
        let mut spec = spec0.clone();
        let (local, w, h, answer, request) = part_local_ink(&spec)?;
        let mut relation = spec.relation.clone();
        if let Some(rel) = &relation {
            if !RELATIONS.contains(&rel.as_str()) {
                return Err(format!(
                    "unknown relation {} (use {})",
                    py_repr_str(rel),
                    py_repr_tuple(&RELATIONS)
                ));
            }
        }
        if relation.as_deref() == Some("between") && i < 2 {
            return Err("'between' needs two earlier parts".into());
        }
        if relation.as_deref() != Some("between") && spec.anchor2.is_some() {
            return Err("anchor2 is only meaningful with relation='between'".into());
        }

        let anchor_idx: Option<usize> = if i == 0 {
            if spec.anchor.is_some() {
                return Err("first part cannot have an anchor".into());
            }
            if !matches!(relation.as_deref(), None | Some("inside_frame")) {
                return Err(format!(
                    "first part relation must be None or 'inside_frame', got {}",
                    py_repr_str(relation.as_deref().unwrap())
                ));
            }
            None
        } else {
            let ai = spec.anchor.unwrap_or(i as i64 - 1);
            if !(0 <= ai && ai < i as i64) {
                return Err(format!(
                    "part {i} anchor {ai} must refer to an earlier part (0..{})",
                    i - 1
                ));
            }
            if relation.is_none() {
                relation = Some("below".into());
            }
            if relation.as_deref() == Some("between") {
                let Some(a2) = spec.anchor2 else {
                    return Err("'between' needs anchor and anchor2".into());
                };
                if !(0 <= a2 && a2 < i as i64) || a2 == ai {
                    return Err(format!(
                        "part {i} anchor2 {a2} must be an earlier part distinct from anchor"
                    ));
                }
            }
            spec.relation = relation.clone();
            spec.anchor = Some(ai);
            Some(ai as usize)
        };
        let mut frame_ink: BTreeMap<(i64, i64), char> = BTreeMap::new();
        let mut inner_bbox: Option<BBox> = None;
        let (ink, bbox): (BTreeMap<(i64, i64), char>, BBox);
        if relation.as_deref() == Some("inside_frame") {
            let fw = w + 2 * (gap + 1);
            let fh = h + 2 * (gap + 1);
            let local_frame = motif_ink("frame", fw, fh)?;
            let (ox, oy) = match anchor_idx {
                None => (0, 0),
                Some(ai) => {
                    let (ax0, _ay0, _ax1, ay1) = placed[ai].bbox;
                    (ax0, ay1 + 1 + gap)
                }
            };
            frame_ink = local_frame
                .iter()
                .map(|((x, y), v)| ((ox + x, oy + y), *v))
                .collect();
            let (ix, iy) = (ox + gap + 1, oy + gap + 1);
            ink = local
                .iter()
                .map(|((x, y), v)| ((ix + x, iy + y), *v))
                .collect();
            inner_bbox = Some((ix, iy, ix + w - 1, iy + h - 1));
            bbox = (ox, oy, ox + fw - 1, oy + fh - 1);
        } else if anchor_idx.is_none() {
            ink = local.clone();
            bbox = (0, 0, w - 1, h - 1);
        } else {
            let ai = anchor_idx.unwrap();
            let (ax0, ay0, ax1, ay1) = placed[ai].bbox;
            let (aw, ah) = (ax1 - ax0 + 1, ay1 - ay0 + 1);
            let rel = relation.as_deref().unwrap();
            let (ox, oy): (i64, i64) = match rel {
                "below" => (ax0, ay1 + 1 + gap),
                "above" => (ax0, ay0 - gap - h),
                "right" | "beside" => (ax1 + 1 + gap, ay0),
                "left" => (ax0 - gap - w, ay0),
                "between" => {
                    let other_idx = spec.anchor2.unwrap() as usize;
                    let (bx0, by0, bx1, by1) = placed[other_idx].bbox;
                    if ax1 < bx0 || bx1 < ax0 {
                        let (left_idx, right_idx) = if ax1 < bx0 {
                            (ai, other_idx)
                        } else {
                            (other_idx, ai)
                        };
                        let left_bbox = placed[left_idx].bbox;
                        let right_bbox = placed[right_idx].bbox;
                        let ox = left_bbox.2 + 1 + gap;
                        let oy = left_bbox.1;
                        let need = ox + w + gap;
                        let dx = (need - right_bbox.0).max(0);
                        if dx != 0 {
                            let mut subset: Vec<Placed> = placed
                                .iter()
                                .filter(|q| q.bbox.0 >= right_bbox.0)
                                .cloned()
                                .collect();
                            shift(&mut subset, dx, 0);
                            // Write back shifted parts (identity by
                            // position in the original list: subset
                            // preserves order of matching parts).
                            let mut it = subset.into_iter();
                            for q in placed.iter_mut() {
                                if q.bbox.0 >= right_bbox.0 {
                                    *q = it.next().unwrap();
                                }
                            }
                        }
                        (ox, oy)
                    } else if ay1 < by0 || by1 < ay0 {
                        let (top_idx, bottom_idx) = if ay1 < by0 {
                            (ai, other_idx)
                        } else {
                            (other_idx, ai)
                        };
                        let top_bbox = placed[top_idx].bbox;
                        let bottom_bbox = placed[bottom_idx].bbox;
                        let ox = top_bbox.0;
                        let oy = top_bbox.3 + 1 + gap;
                        let need = oy + h + gap;
                        let dy = (need - bottom_bbox.1).max(0);
                        if dy != 0 {
                            let mut subset: Vec<Placed> = placed
                                .iter()
                                .filter(|q| q.bbox.1 >= bottom_bbox.1)
                                .cloned()
                                .collect();
                            shift(&mut subset, 0, dy);
                            let mut it = subset.into_iter();
                            for q in placed.iter_mut() {
                                if q.bbox.1 >= bottom_bbox.1 {
                                    *q = it.next().unwrap();
                                }
                            }
                        }
                        (ox, oy)
                    } else {
                        return Err(format!(
                            "part {i}: anchors {} and {} overlap in both axes; 'between' is ambiguous",
                            spec.anchor.unwrap(),
                            spec.anchor2.unwrap()
                        ));
                    }
                }
                "shared_border" | "connected" | "touching" => (ax1 + 1, ay0),
                "interleaved" => {
                    let mut dy = (ah / 2).max(1);
                    if dy >= ah {
                        dy = ah - 1;
                    }
                    (ax1 + 1 + gap, ay0 + dy)
                }
                "overlap_bbox" => {
                    let mut found: Option<(i64, i64, i64)> = None;
                    for dy in -(h - 1)..ah {
                        for dx in -(w - 1)..aw {
                            if dx == 0 && dy == 0 {
                                continue;
                            }
                            let cand: BTreeMap<(i64, i64), char> = local
                                .iter()
                                .map(|((x, y), v)| ((ax0 + dx + x, ay0 + dy + y), *v))
                                .collect();
                            if !collides(&placed, &cand) {
                                let ovx = ax1.min(ax0 + dx + w - 1) - ax0.max(ax0 + dx) + 1;
                                let ovy = ay1.min(ay0 + dy + h - 1) - ay0.max(ay0 + dy) + 1;
                                let score = ovx * ovy;
                                if found.is_none_or(|(s, _, _)| score > s) {
                                    found = Some((score, ax0 + dx, ay0 + dy));
                                }
                            }
                        }
                    }
                    match found {
                        Some((_, ox, oy)) => (ox, oy),
                        None => {
                            return Err(format!(
                                "part {i}: no overlapping placement without ink collision against part {}",
                                spec.anchor.unwrap()
                            ))
                        }
                    }
                }
                other => return Err(format!("unsupported relation {}", py_repr_str(other))),
            };
            ink = local
                .iter()
                .map(|((x, y), v)| ((ox + x, oy + y), *v))
                .collect();
            bbox = (ox, oy, ox + w - 1, oy + h - 1);
        }
        if collides(&placed, &ink) || collides(&placed, &frame_ink) {
            return Err(format!(
                "part {i} ({}, relation {}) collides with ink already placed; choose another relation/anchor",
                spec.kind,
                match &relation {
                    Some(r) => py_repr_str(r),
                    None => "None".into(),
                }
            ));
        }
        placed.push(Placed {
            spec,
            ink,
            bbox,
            inner_bbox,
            answer_text: answer,
            request,
            frame_ink,
        });
    }
    let min_x = placed.iter().map(|p| p.bbox.0).min().unwrap();
    let min_y = placed.iter().map(|p| p.bbox.1).min().unwrap();
    shift(&mut placed, -min_x, -min_y);
    Ok(placed)
}

fn relation_holds(parts: &[PlacedPart]) -> Vec<String> {
    let mut bad: Vec<String> = Vec::new();
    for p in parts {
        let Some(rel) = &p.relation else { continue };
        let (x0, y0, x1, y1) = p.bbox;
        if rel == "inside_frame" {
            let Some((ix0, iy0, ix1, iy1)) = p.inner_bbox else {
                bad.push(format!("part {}: inside_frame, no frame", p.index));
                continue;
            };
            if !(x0 < ix0 && y0 < iy0 && ix1 < x1 && iy1 < y1) {
                bad.push(format!("part {}: inner bbox not inside frame", p.index));
            }
            if let Some(anchor) = p.anchor {
                let a = parts[anchor as usize].bbox;
                if !(y0 > a.3) {
                    bad.push(format!("part {}: framed block not below anchor", p.index));
                }
            }
            continue;
        }
        let anchor = p.anchor.unwrap();
        let (ax0, ay0, ax1, ay1) = parts[anchor as usize].bbox;
        if rel == "between" {
            let anchor2 = p.anchor2.unwrap();
            let (bx0, by0, bx1, by1) = parts[anchor2 as usize].bbox;
            let ok = (ax1 < x0 && x1 < bx0)
                || (bx1 < x0 && x1 < ax0)
                || (ay1 < y0 && y1 < by0)
                || (by1 < y0 && y1 < ay0);
            if !ok {
                bad.push(format!(
                    "part {}: not between parts {anchor} and {anchor2}",
                    p.index
                ));
            }
            continue;
        }
        let ok = match rel.as_str() {
            "below" => y0 > ay1,
            "above" => y1 < ay0,
            "right" => x0 > ax1,
            "left" => x1 < ax0,
            "beside" => x0 > ax1 && y0 <= ay1 && ay0 <= y1,
            "touching" | "shared_border" | "connected" => x0 == ax1 + 1 && y0 <= ay1 && ay0 <= y1,
            "interleaved" => x0 > ax1 && y0 > ay0 && y0 <= ay1 && y1 > ay1,
            "overlap_bbox" => x0 <= ax1 && ax0 <= x1 && y0 <= ay1 && ay0 <= y1,
            _ => false,
        };
        if !ok {
            bad.push(format!(
                "part {}: relation {} to part {anchor} not honored (bbox ({x0}, {y0}, {x1}, {y1}) vs ({ax0}, {ay0}, {ax1}, {ay1}))",
                p.index,
                py_repr_str(rel)
            ));
        }
    }
    bad
}

// ---------------------------------------------------------------------------
// Private rules + task assembly
// ---------------------------------------------------------------------------

/// Compositional private rules: exclusion cover + exact total +
/// exact count per symbol + position pinning of every
/// non-majority symbol.
fn private_rules(ideal: &Drawing, color: &str) -> Vec<Rule> {
    let mut rules = exclusion_cover_rules(ideal);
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
        // Python max(used, key=count): first maximum wins.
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

/// One compositional task: engine Task + placed parts.
#[derive(Clone, Debug)]
pub struct CompositionalTask {
    /// The underlying task.
    pub task: Task,
    /// Answer parts, for multi-part tasks.
    pub parts: Vec<PlacedPart>,
    /// Colour name.
    pub color: String,
}

impl CompositionalTask {
    /// Prompt text sent to the model.
    pub fn prompt(&self) -> &str {
        &self.task.prompt
    }
    /// Ideal (reference) drawing.
    pub fn ideal(&self) -> &Drawing {
        &self.task.ideal
    }
    /// Plain-format rows of the ideal drawing.
    pub fn plain_rows(&self) -> Vec<String> {
        let mut reverse: BTreeMap<String, String> = BTreeMap::new();
        for p in &self.parts {
            reverse.insert(p.internal_symbol.clone(), p.symbol.clone());
            if let (Some(idot), Some(dot)) = (&p.internal_dot, &p.dot_symbol) {
                reverse.insert(idot.clone(), dot.clone());
            }
        }
        self.ideal()
            .cells
            .iter()
            .map(|row| {
                row.iter()
                    .map(|cell| match cell {
                        None => ".".to_string(),
                        Some(b) => reverse
                            .get(&b.symbol)
                            .cloned()
                            .unwrap_or_else(|| b.symbol.clone()),
                    })
                    .collect::<Vec<_>>()
                    .join("")
            })
            .collect()
    }

    /// Score a plain-grid answer JOINTLY, with per-part diagnostics.
    pub fn verify_compositional_answer(&self, answer: &str) -> CompositionalResult {
        let (width, height) = (self.task.width, self.task.height);
        if width == 0 || height == 0 {
            // Hand-mutated zero grid: Drawing::from_cells would
            // panic. No answer can be correct on a zero grid.
            let issue = format!("task grid is {width}x{height}; no answer can be correct");
            return CompositionalResult {
                write: WriteResult {
                    result: 0.0,
                    all_satisfied: false,
                    test_a: None,
                    test_b: None,
                    rule_results: Vec::new(),
                    form_issues: vec![issue.clone()],
                    n_filled: 0,
                    reference_size: self.ideal().n_filled(),
                    verdict: 0.0,
                    rules_satisfied: 0,
                    rules_total: self.task.rules.len(),
                    contentful_rules_satisfied: 0,
                    cells_matching: 0,
                    cells_total: 0,
                    content_score: 0.0,
                    content_cells_matching: 0,
                    content_cells_total: 0,
                    form_score: 0.0,
                    form_issue_count: 1,
                },
                per_part: Vec::new(),
                form_issues: vec![issue],
            };
        }
        let lines: Vec<&str> = answer.trim_matches('\n').split('\n').collect();
        let mut issues: Vec<String> = Vec::new();
        if lines.len() != height {
            issues.push(format!(
                "answer has {} lines, expected {height}",
                lines.len()
            ));
        }
        // The prompt promises a part's dot symbol only when that
        // part really has dot ink (2026-12-20 prompt fix); a
        // configured `dot_symbol` may still be stored on a no-dot
        // part. Acceptance must match prompt + ideal exactly,
        // mirroring semantic.rs per part: a part's dot symbol is
        // promised only when it is distinct from that part's body
        // symbol (plain and internal), the part's ink contains
        // dot-token cells, AND the ideal contains dot-token
        // cells. A cell drawn with some part's dot symbol is a
        // form issue unless it sits in the composition block of a
        // part that allows that symbol there (as its body symbol,
        // or as its promised dot symbol), or outside every part's
        // block while some part allows it (extra ink with an
        // allowed symbol: a pure content error, as in semantic).
        // So in a mixed composition the dot symbol of the dotted
        // part is still a form issue inside a no-dot part's block,
        // and a dot symbol promised by no part is a form issue
        // everywhere. The cell is still kept in the drawing so
        // the content error is counted cell for cell, and the
        // form issue forces the binary verdict to 0. A wholly
        // unknown symbol (neither any part's body nor any part's
        // configured dot) is kept the same way (2026-12-20
        // unknown-symbol residual, mirroring semantic.rs): the
        // prompt allows only the stated symbol(s) and '.', so an
        // unknown-symbol cell differs from the ideal whatever the
        // ideal holds there, and dropping it hid the content
        // error of extra ink on background (verdict was already 0
        // via the form issue, but content error read 0). It is
        // kept under a sentinel token distinct from every part's
        // internal body/dot tokens and from every ideal token --
        // the actual character may not be a valid engine token at
        // all (space, delimiters) -- in the task colour, so each
        // such cell is exactly one content mismatch plus one form
        // issue, the same accounting as an unpromised dot symbol,
        // never two content mismatches for one cell. Overlapping
        // blocks are lenient: a cell inside any allowing part's
        // block is allowed, since part attribution there is
        // ambiguous. When a dot symbol equals a body symbol those
        // cells are body cells (merged dots); generation rejects
        // dot == body within a part, and content comparison then
        // decides.
        let dot_promised: Vec<bool> = self
            .parts
            .iter()
            .map(|p| match (&p.dot_symbol, &p.internal_dot) {
                (Some(dot), Some(idot)) => {
                    dot != &p.symbol
                        && idot != &p.internal_symbol
                        && p.ink.values().any(|tok| tok == idot)
                        && self
                            .ideal()
                            .filled_cells()
                            .iter()
                            .any(|b| &b.symbol == idot)
                }
                _ => false,
            })
            .collect();
        // Plain -> internal token. Insert in increasing priority
        // so an unpromised dot entry can never shadow a body or
        // promised-dot entry for the same plain symbol (in
        // generated tasks the token is a function of the plain
        // symbol, so entries agree; the priority only matters
        // for hand-mutated part fields).
        let mut plain_to_internal: BTreeMap<String, String> = BTreeMap::new();
        for (p, promised) in self.parts.iter().zip(&dot_promised) {
            if !promised {
                if let Some(dot) = &p.dot_symbol {
                    // Kept (with the token generation would have
                    // stored when no internal dot token is set,
                    // never an empty token, which Block rejects)
                    // so the content error is counted, exactly as
                    // for a wholly unknown symbol.
                    plain_to_internal.insert(
                        dot.clone(),
                        p.internal_dot.clone().unwrap_or_else(|| {
                            internal_token(dot).unwrap_or_else(|_| "unpromised-dot".to_string())
                        }),
                    );
                }
            }
        }
        for (p, promised) in self.parts.iter().zip(&dot_promised) {
            if *promised {
                if let (Some(dot), Some(idot)) = (&p.dot_symbol, &p.internal_dot) {
                    plain_to_internal.insert(dot.clone(), idot.clone());
                }
            }
        }
        for p in &self.parts {
            plain_to_internal.insert(p.symbol.clone(), p.internal_symbol.clone());
        }
        // Sentinel for unknown-symbol cells (see above): a valid
        // token guaranteed distinct from every configured internal
        // token (any part's body or dot), from every token a known
        // cell can carry, and from every token in the ideal, so no
        // ideal cell can ever match it. Distinct unknown
        // characters collapse to it; that loses nothing, since
        // content is scored cell-by-cell against the ideal and
        // every such cell mismatches regardless of which unknown
        // character it was (the character itself is preserved in
        // the form issue).
        let mut unknown_token = "unknown-symbol".to_string();
        while self.parts.iter().any(|p| {
            p.internal_symbol == unknown_token
                || p.internal_dot.as_deref() == Some(unknown_token.as_str())
        }) || plain_to_internal.values().any(|tok| tok == &unknown_token)
            || self
                .ideal()
                .filled_cells()
                .iter()
                .any(|b| b.symbol == unknown_token)
        {
            unknown_token.push('x');
        }
        let in_block = |p: &PlacedPart, x: usize, y: usize| {
            let (x0, y0, x1, y1) = p.bbox;
            x as i64 >= x0 && x as i64 <= x1 && y as i64 >= y0 && y as i64 <= y1
        };
        let dot_symbol_allowed_at = |ch_s: &str, x: usize, y: usize| -> bool {
            let mut allowed_somewhere = false;
            let mut in_any_block = false;
            for (p, promised) in self.parts.iter().zip(&dot_promised) {
                let allows =
                    ch_s == p.symbol || (*promised && p.dot_symbol.as_deref() == Some(ch_s));
                allowed_somewhere |= allows;
                if in_block(p, x, y) {
                    in_any_block = true;
                    if allows {
                        return true;
                    }
                }
            }
            allowed_somewhere && !in_any_block
        };
        // Hand-mutated colour/token fields that are not valid
        // engine tokens score as form issues, never panic in
        // Block::new; generated tasks are valid by construction.
        let block_color = if is_valid_token(&self.color) {
            self.color.clone()
        } else {
            issues.push(format!(
                "task colour {} is not a valid token",
                py_repr_str(&self.color)
            ));
            "red".to_string()
        };
        if self.ideal().n_filled() == 0 {
            // Empty evidence is not a perfect content score.
            issues.push("task ideal is empty; no answer can be correct".to_string());
        }
        let mut blocks: Vec<Block> = Vec::new();
        for (y, line) in lines.iter().take(height).enumerate() {
            let line_chars: Vec<char> = line.chars().collect();
            if line_chars.len() != width {
                issues.push(format!(
                    "line {y} has {} cells, expected {width}",
                    line_chars.len()
                ));
            }
            for (x, ch) in line_chars.iter().take(width).enumerate() {
                if *ch == '.' {
                    continue;
                }
                let ch_s = ch.to_string();
                match plain_to_internal.get(&ch_s) {
                    None => {
                        issues.push(format!(
                            "line {y} cell {x}: symbol {} not allowed",
                            py_repr_str(&ch_s)
                        ));
                        // Kept, not dropped: extra ink on
                        // background must count as a content
                        // mismatch exactly as allowed-symbol extra
                        // ink does; substitution for ideal ink was
                        // already one mismatch and stays exactly
                        // one.
                        blocks.push(Block::new(x, y, block_color.clone(), unknown_token.clone()));
                    }
                    Some(token) if !is_valid_token(token) => {
                        issues.push(format!(
                            "line {y} cell {x}: symbol {} not allowed",
                            py_repr_str(&ch_s)
                        ));
                        blocks.push(Block::new(x, y, block_color.clone(), unknown_token.clone()));
                    }
                    Some(token) => {
                        let is_dot_symbol = self
                            .parts
                            .iter()
                            .any(|p| p.dot_symbol.as_deref() == Some(ch_s.as_str()));
                        if is_dot_symbol && !dot_symbol_allowed_at(&ch_s, x, y) {
                            issues.push(format!(
                                "line {y} cell {x}: symbol {} not allowed",
                                py_repr_str(&ch_s)
                            ));
                        }
                        blocks.push(Block::new(x, y, block_color.clone(), token.clone()));
                    }
                }
            }
        }
        let drawing = Drawing::from_cells(width, height, blocks);
        let mut write = verify_drawing(&self.task, &drawing);
        write.content_cells_total = width * height;
        write.content_cells_matching = (0..height)
            .map(|y| {
                (0..width)
                    .filter(|&x| {
                        drawing.cells[y][x]
                            == self
                                .ideal()
                                .cells
                                .get(y)
                                .and_then(|row| row.get(x))
                                .cloned()
                                .unwrap_or(None)
                    })
                    .count()
            })
            .sum();
        write.content_score = if write.content_cells_total > 0 && self.ideal().n_filled() > 0 {
            write.content_cells_matching as f64 / write.content_cells_total as f64
        } else {
            0.0
        };
        if !issues.is_empty() {
            write.verdict = 0.0;
            write.result = 0.0;
            let mut form_issues = issues.clone();
            form_issues.extend(write.form_issues.iter().cloned());
            write.form_issues = form_issues;
            write.form_issue_count = write.form_issues.len();
            write.form_score = 0.0f64.max(1.0 - issues.len() as f64 / 1.max(height) as f64);
        }
        let mut per_part = Vec::new();
        for p in &self.parts {
            let (x0, y0, x1, y1) = p.bbox;
            // Intersect with the grid: a hand-mutated bbox
            // outside it (or inverted) must not panic or loop
            // over an absurd range; it simply cannot be exact.
            let (ix0, iy0) = (x0.max(0), y0.max(0));
            let (ix1, iy1) = (x1.min(width as i64 - 1), y1.min(height as i64 - 1));
            let bbox_in_grid = x0 >= 0
                && y0 >= 0
                && x1 < width as i64
                && y1 < height as i64
                && x0 <= x1
                && y0 <= y1;
            let cells_total = if ix1 >= ix0 && iy1 >= iy0 {
                ((ix1 - ix0 + 1) * (iy1 - iy0 + 1)) as usize
            } else {
                0
            };
            let mut cells_matching = 0usize;
            for y in iy0..=iy1 {
                for x in ix0..=ix1 {
                    let ideal_cell = self
                        .ideal()
                        .cells
                        .get(y as usize)
                        .and_then(|row| row.get(x as usize))
                        .cloned()
                        .unwrap_or(None);
                    if drawing.cells[y as usize][x as usize] == ideal_cell {
                        cells_matching += 1;
                    }
                }
            }
            let ink_matching = p
                .ink
                .iter()
                .filter(|((x, y), tok)| {
                    *x >= 0
                        && *y >= 0
                        && drawing
                            .cells
                            .get(*y as usize)
                            .and_then(|row| row.get(*x as usize))
                            .and_then(|cell| cell.as_ref())
                            .is_some_and(|b| &b.symbol == *tok)
                })
                .count();
            per_part.push(PartDiagnostic {
                index: p.index,
                kind: p.kind.clone(),
                correct: bbox_in_grid
                    && cells_total > 0
                    && cells_matching == cells_total
                    && ink_matching == p.ink.len(),
                ink_matching,
                ink_total: p.ink.len(),
                cells_matching,
                cells_total,
                error_cells: cells_total - cells_matching,
            });
        }
        CompositionalResult {
            write,
            per_part,
            form_issues: issues,
        }
    }
}

/// Prompt leak audit (computed answers + ideal rows).
pub fn leak_check_compositional(comp: &CompositionalTask) -> Vec<String> {
    let mut leaks: Vec<String> = Vec::new();
    let content = comp
        .parts
        .iter()
        .map(|p| p.request.clone())
        .collect::<Vec<_>>()
        .join(" ");
    for p in &comp.parts {
        if p.kind == "arithmetic" {
            if let Some(answer) = &p.answer_text {
                if standalone_number_present(answer, &content) {
                    leaks.push(format!(
                        "arithmetic answer {} appears in prompt content",
                        py_repr_str(answer)
                    ));
                }
            }
        }
    }
    for row in comp.plain_rows() {
        if !row.trim_matches('.').is_empty() && comp.prompt().contains(&row) {
            leaks.push("ideal row appears in prompt".into());
            break;
        }
    }
    leaks
}

pub(crate) fn standalone_number_present(answer: &str, text: &str) -> bool {
    let q: Vec<char> = text.chars().collect();
    let a: Vec<char> = answer.chars().collect();
    if a.is_empty() || a.len() > q.len() {
        return false;
    }
    (0..=q.len() - a.len()).any(|i| {
        q[i..i + a.len()] == a[..]
            && (i == 0 || !q[i - 1].is_numeric())
            && (i + a.len() == q.len() || !q[i + a.len()].is_numeric())
    })
}

fn relation_text(rel: &str, anchor: Option<i64>, anchor2: Option<i64>) -> String {
    let a = anchor
        .map(|x| x.to_string())
        .unwrap_or_else(|| "None".into());
    let b = anchor2
        .map(|x| x.to_string())
        .unwrap_or_else(|| "None".into());
    match rel {
        "above" => format!("above part {a}"),
        "below" => format!("below part {a}"),
        "left" => format!("to the left of part {a}"),
        "right" => format!("to the right of part {a}"),
        "inside_frame" => "inside a frame border".into(),
        "interleaved" => format!(
            "with rows interleaved with part {a} (row ranges partially overlap, columns disjoint)"
        ),
        "shared_border" => {
            format!("sharing a border with part {a} (composition blocks touch, rows overlap)")
        }
        "connected" => {
            format!("connected to part {a} by a shared border (composition blocks touch, rows overlap)")
        }
        "overlap_bbox" => format!(
            "with composition block overlapping part {a}'s composition block (ink cells never collide)"
        ),
        "beside" => format!("beside part {a} (columns disjoint, rows overlap)"),
        "touching" => format!("touching part {a} (composition blocks touch, rows overlap)"),
        "between" => format!("between part {a} and part {b}"),
        other => other.to_string(),
    }
}

// Signature mirrors the Python original parameter-for-parameter;
// grouping into a struct would diverge from the ported API.
#[allow(clippy::too_many_arguments)]
fn assemble(
    specs: &[PartSpec],
    seed: u64,
    task_id: &str,
    width: Option<i64>,
    height: Option<i64>,
    padding: i64,
    color: &str,
    certify: bool,
    public_count: bool,
) -> Result<CompositionalTask, String> {
    if specs.is_empty() {
        return Err("a composition needs at least one part".into());
    }
    if specs.len() > MAX_PARTS {
        return Err(format!("a composition is capped at {MAX_PARTS} parts"));
    }
    if !(0..=MAX_GRID_DIM).contains(&padding) {
        return Err(format!("padding must be 0..={MAX_GRID_DIM}, got {padding}"));
    }
    for (name, dim) in [("width", width), ("height", height)] {
        if let Some(dim) = dim {
            if !(1..=MAX_GRID_DIM).contains(&dim) {
                return Err(format!("{name} must be 1..={MAX_GRID_DIM}, got {dim}"));
            }
        }
    }
    if !is_valid_token(color) {
        return Err(format!("invalid colour {}", py_repr_str(color)));
    }
    let mut placed = place(specs, 2)?;
    let comp_w = placed.iter().map(|p| p.bbox.2).max().unwrap() + 1;
    let comp_h = placed.iter().map(|p| p.bbox.3).max().unwrap() + 1;
    let grid_w = width.unwrap_or(comp_w + 2 * padding);
    let grid_h = height.unwrap_or(comp_h + 2 * padding);
    if grid_w > MAX_GRID_DIM
        || grid_h > MAX_GRID_DIM
        || grid_w
            .checked_mul(grid_h)
            .is_none_or(|cells| cells > MAX_GRID_CELLS)
    {
        return Err(format!("grid {grid_w}x{grid_h} is too large"));
    }
    if comp_w > grid_w || comp_h > grid_h {
        return Err(format!(
            "composition needs {comp_w}x{comp_h}, grid is {grid_w}x{grid_h}; enlarge the grid (never clipped)"
        ));
    }
    shift(&mut placed, (grid_w - comp_w) / 2, (grid_h - comp_h) / 2);
    let mut blocks: Vec<Block> = Vec::new();
    let mut parts: Vec<PlacedPart> = Vec::new();
    for (i, p) in placed.iter().enumerate() {
        let internal = internal_token(&p.spec.symbol)?;
        let internal_dot = match &p.spec.dot_symbol {
            Some(d) => Some(internal_token(d)?),
            None => None,
        };
        let mut ink: BTreeMap<(i64, i64), String> = BTreeMap::new();
        for ((x, y), cls) in &p.ink {
            let tok = if *cls == '#' {
                internal.clone()
            } else {
                internal_dot.clone().unwrap_or_else(|| internal.clone())
            };
            ink.insert((*x, *y), tok.clone());
            blocks.push(Block::new(*x as usize, *y as usize, color, tok));
        }
        for (x, y) in p.frame_ink.keys() {
            ink.insert((*x, *y), internal.clone());
            blocks.push(Block::new(
                *x as usize,
                *y as usize,
                color,
                internal.clone(),
            ));
        }
        parts.push(PlacedPart {
            index: i,
            kind: p.spec.kind.clone(),
            request: p.request.clone(),
            answer_text: p.answer_text.clone(),
            relation: p.spec.relation.clone(),
            anchor: p.spec.anchor,
            symbol: p.spec.symbol.clone(),
            dot_symbol: p.spec.dot_symbol.clone(),
            internal_symbol: internal,
            internal_dot,
            bbox: p.bbox,
            inner_bbox: p.inner_bbox,
            ink,
            anchor2: p.spec.anchor2,
            language: p.spec.language.clone(),
        });
    }
    let ideal = Drawing::from_cells(grid_w as usize, grid_h as usize, blocks);
    let violations = relation_holds(&parts);
    if !violations.is_empty() {
        return Err(format!(
            "layout violated its relations: {}",
            engine_core::py_repr_str_list(&violations)
        ));
    }
    let rules = private_rules(&ideal, color);
    let symbols = ideal.symbols_used();
    let mut unique = false;
    let mut method = "compositional-construction".to_string();
    let mut detail = "ideal is the whole composition, correct by construction; private constraints pin the whole grid cell for cell; headline verdict is joint".to_string();
    if certify {
        let t0 = Instant::now();
        let result = prove_unique(
            &rules,
            &ideal,
            grid_w as usize,
            grid_h as usize,
            &[color.to_string()],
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
    // 2026-12-20, following the semantic fix): each part's
    // rectangle is named a composition block, not an ink
    // bounding box (ink need not touch its sides); a dot symbol
    // is promised only when the part really has dot ink, merged
    // dots are stated, and a part with no dot ink says so
    // without naming any dot symbol; glyph conventions (cell
    // size, scale, spacing, alignment, direction) and the exact
    // motif geometry are stated. Stored part fields (including
    // a configured but unused dot_symbol), the ideal, seeds and
    // selection are untouched. Convention numbers are spelled
    // out so no new standalone digit can coincide with an
    // arithmetic answer and trigger a redraw.
    let mut sentences: Vec<String> = vec![format!(
        "Draw ONE composition of {} part(s) on a {grid_w} by {grid_h} grid, x from 0 to {} left to right, y from 0 to {} top to bottom. The parts form a single drawing and are verified together as one composition, not separately. Each part's composition block is the rectangle occupied by the part, including any empty rows or columns at its edges; ink need not touch all four sides of a part's block. Every cell not filled by a part or a frame border is empty.",
        parts.len(),
        grid_w - 1,
        grid_h - 1
    )];
    for (p, placed_part) in parts.iter().zip(placed.iter()) {
        let (x0, y0, x1, y1) = p.bbox;
        let has_dot_ink = placed_part.ink.values().any(|cls| *cls == 'o');
        let sym = match (&p.dot_symbol, has_dot_ink) {
            (Some(dot), true) => format!(
                "using only the symbol {} for the body and {} for dots",
                py_repr_str(&p.symbol),
                py_repr_str(dot)
            ),
            (None, true) => format!(
                "using only the symbol {}; the glyphs' dot cells are drawn with the same symbol {} as the body and are not distinguished from body cells",
                py_repr_str(&p.symbol),
                py_repr_str(&p.symbol)
            ),
            (_, false) => format!(
                "using only the symbol {}; there are no dot cells in this part",
                py_repr_str(&p.symbol)
            ),
        };
        let mut rel = String::new();
        if let Some(r) = &p.relation {
            rel = format!(", {}", relation_text(r, p.anchor, p.anchor2));
            if r == "inside_frame" {
                if let Some(anchor) = p.anchor {
                    rel += &format!(", the framed block below part {anchor}");
                }
            }
        }
        let mut inner = String::new();
        if let Some((ix0, iy0, ix1, iy1)) = p.inner_bbox {
            inner = format!(
                " The frame border is the rectangle x {x0} to {x1}, y {y0} to {y1}, drawn with the symbol {}; the part itself occupies the block x {ix0} to {ix1}, y {iy0} to {iy1}, including any empty rows or columns at its edges.",
                py_repr_str(&p.symbol)
            );
        }
        // Glyph conventions for glyph parts; exact geometry for
        // motifs (motif width/height are cells directly, the
        // part scale does not apply to them).
        let conventions = if p.kind == "motif" {
            let motif = placed_part.spec.motif.as_deref().unwrap_or("frame");
            let geometry = match motif {
                "frame" => "the border cells of its block are filled and its interior cells are empty in this part",
                "diamond" => "a cell at offset (dx, dy) from the block's top-left corner is filled exactly when the absolute difference between one and (the absolute value of dx minus cx, divided by cx, plus the absolute value of dy minus cy, divided by cy) is less than thirty-four hundredths, where cx is half of (the block width minus one) and cy is half of (the block height minus one), each at least one",
                "cross" => "the middle column and the middle row of its block are filled (the column and row whose offsets from the block's top-left corner are the block width and height divided by two, rounded down) and its other cells are empty in this part",
                "checker" => "cells whose offsets from the block's top-left corner sum to an even number are filled and its other cells are empty in this part",
                "triangle" => "the whole bottom row of its block is filled, and in each row at offset dy from the block's top, cells are also filled at horizontal offset floor((the block width minus one) times dy divided by (the block height minus one)) and at that offset's mirror image in the block; its other cells are empty in this part",
                _ => "every other row of its block is filled starting with the top row, and its other rows are empty in this part",
            };
            format!(" Motif geometry: {geometry}.")
        } else {
            let answer = p.answer_text.as_deref().unwrap_or("");
            let has_arabic = answer.chars().any(is_arabic_char);
            let has_non_arabic = answer.chars().any(|ch| ch != ' ' && !is_arabic_char(ch));
            let cell_sizes = match (has_arabic, has_non_arabic) {
                (true, true) => "Arabic glyph cells are seven base pixels wide by nine tall and other glyph cells are five base pixels wide by seven tall",
                (true, false) => "each glyph cell is seven base pixels wide by nine tall",
                _ => "each glyph cell is five base pixels wide by seven tall",
            };
            let direction = if has_arabic {
                "Arabic letters are drawn in their isolated forms and the characters are laid out right to left (the first character is rightmost) with glyphs not mirrored"
            } else {
                "the characters are laid out left to right (the first character is leftmost)"
            };
            let scale_word = spell_number(placed_part.spec.scale.max(0) as usize);
            format!(
                " Glyph conventions for this part: each character is drawn in the conventional block-letter form of a fixed pixel font; {cell_sizes}; the scale factor is {scale_word}, so each base pixel becomes a {scale_word} by {scale_word} block of cells; adjacent glyph cells are separated by exactly one blank base-pixel column (scaled with the glyphs) and glyph cells are bottom-aligned within the part's block; {direction}."
            )
        };
        sentences.push(format!(
            "Part {}: {}, {sym}{rel}; its composition block is exactly x {x0} to {x1}, y {y0} to {y1}.{inner}{conventions}",
            p.index, p.request
        ));
    }
    if public_count {
        sentences.push(format!(
            "Exactly {} cells are filled in total; every other cell is empty.",
            ideal.n_filled()
        ));
    }
    sentences.push(format!(
        "Answer with exactly {grid_h} lines of exactly {grid_w} characters each: the part's filled symbol where a cell is filled, '.' where it is empty. No other text."
    ));
    let prompt = sentences.join(" ");
    let n_position = rules.iter().filter(|r| r.kind == "position").count();
    let description = format!(
        "COMPOSITIONAL {}",
        parts
            .iter()
            .map(|p| {
                format!(
                    "{}:{}@({}, {}, {}, {})",
                    p.kind,
                    match &p.answer_text {
                        Some(t) => py_repr_str(t),
                        None => "None".into(),
                    },
                    p.bbox.0,
                    p.bbox.1,
                    p.bbox.2,
                    p.bbox.3
                )
            })
            .collect::<Vec<_>>()
            .join("; ")
    );
    let mut task = Task::new(
        task_id,
        seed,
        grid_w as usize,
        grid_h as usize,
        "irregular",
        "constrained",
        symbols,
        vec![color.to_string()],
        rules.clone(),
        ideal,
    );
    task.description = description;
    task.prompt = prompt;
    task.unique = unique;
    task.uniqueness_method = method;
    task.uniqueness_detail = detail;
    task.position_rule_fraction = if rules.is_empty() {
        0.0
    } else {
        n_position as f64 / rules.len() as f64
    };
    task.global_only_unique = unique;
    let comp = CompositionalTask {
        task,
        parts,
        color: color.to_string(),
    };
    let leaks = leak_check_compositional(&comp);
    if !leaks.is_empty() {
        // Python raises RuntimeError here.
        return Err(format!(
            "compositional task leaks: {}",
            engine_core::py_repr_str_list(&leaks)
        ));
    }
    Ok(comp)
}

// ---------------------------------------------------------------------------
// Seed-driven generator
// ---------------------------------------------------------------------------

fn random_part(
    rng: &mut PyRandom,
    kind: &str,
    symbol: &str,
    languages: &[String],
    force_language: Option<&str>,
) -> PartSpec {
    // Scale axis: short parts are sometimes drawn at scale 2.
    // (Drawn first, for every kind, exactly as Python.)
    let mut scale: i64 = if rng.random() < 0.22 { 2 } else { 1 };
    let mut dot: Option<String> = None;
    let mut spec = PartSpec::new(kind);
    spec.symbol = symbol.to_string();
    match kind {
        "letter" | "word" | "text" => {
            let language = match force_language {
                Some(l) => l.to_string(),
                None => rng.choice(languages).clone(),
            };
            if kind == "letter" {
                let ch: String = if language == "ar" {
                    rng.choice(&arabic_glyphs()).to_string()
                } else {
                    rng.choice(&LATIN_LETTERS).to_string()
                };
                if ch.chars().any(is_arabic_char) {
                    dot = Some(if symbol != "-" { "-" } else { "+" }.into());
                }
                spec.text = Some(ch);
                spec.dot_symbol = dot;
                spec.language = Some(language);
                spec.scale = scale;
                return spec;
            }
            let pool = if kind == "word" {
                words_by_language(&language)
            } else {
                texts_by_language(&language)
            };
            let text = rng.choice(pool).to_string();
            if text.chars().any(is_arabic_char) {
                dot = Some(if symbol != "-" { "-" } else { "+" }.into());
            }
            if text.chars().count() > 4 {
                scale = 1;
            }
            spec.text = Some(text);
            spec.dot_symbol = dot;
            spec.language = Some(language);
            spec.scale = scale;
            spec
        }
        "number" => {
            let n = rng.randint(2, 4);
            let lo = 10i64.pow((n - 1) as u32);
            let hi = 10i64.pow(n as u32) - 1;
            let text = rng.randint(lo, hi).to_string();
            spec.scale = if text.len() <= 3 { scale } else { 1 };
            spec.text = Some(text);
            spec
        }
        "arithmetic" => {
            let op = rng.choice(&["+", "-", "*"]).to_string();
            let (a, b) = match op.as_str() {
                "*" => (rng.randint(12, 99), rng.randint(12, 99)),
                "+" => (rng.randint(101, 999), rng.randint(101, 999)),
                _ => {
                    let a = rng.randint(201, 999);
                    let b = rng.randint(101, a - 1);
                    (a, b)
                }
            };
            spec.a = Some(a);
            spec.b = Some(b);
            spec.op = op;
            spec
        }
        _ => {
            // motif
            spec.motif = Some(rng.choice(&MOTIFS).to_string());
            spec.width = Some(*rng.choice(&[11i64, 13, 15, 17, 19, 21]));
            spec.height = Some(*rng.choice(&[7i64, 9, 11, 13]));
            spec
        }
    }
}

/// Options for `generate_compositional_task` (Python kwargs).
#[derive(Clone, Debug)]
pub struct CompositionalOptions {
    /// Grid width in cells.
    pub width: Option<i64>,
    /// Grid height in cells.
    pub height: Option<i64>,
    /// Number of parts.
    pub n_parts: Option<usize>,
    /// Kinds.
    pub kinds: Option<Vec<String>>,
    /// Languages.
    pub languages: Option<Vec<String>>,
    /// Symbols.
    pub symbols: Option<Vec<String>>,
    /// Colour name.
    pub color: String,
    /// Padding in cells.
    pub padding: i64,
    /// Whether to certify uniqueness before issuing.
    pub certify: bool,
    /// Whether the filled-cell count is stated publicly in the prompt.
    pub public_count: bool,
}
impl Default for CompositionalOptions {
    fn default() -> Self {
        CompositionalOptions {
            width: None,
            height: None,
            n_parts: None,
            kinds: None,
            languages: None,
            symbols: None,
            color: "red".into(),
            padding: 2,
            certify: true,
            public_count: true,
        }
    }
}

/// Seed-driven compositional task: randomly mixes part kinds,
/// relations, symbols. Deterministic in `seed`. If a grid size is
/// given and a drawn composition does not fit, the draw is retried
/// from the same seeded stream (never clipped); after 200 attempts
/// an error is returned.
pub fn generate_compositional_task(
    seed: u64,
    opts: &CompositionalOptions,
) -> Result<CompositionalTask, String> {
    let kind_pool: Vec<String> = match &opts.kinds {
        Some(k) => k.clone(),
        None => KINDS.iter().map(|s| s.to_string()).collect(),
    };
    if kind_pool.is_empty() || kind_pool.iter().any(|k| !KINDS.contains(&k.as_str())) {
        return Err(format!(
            "kinds must be a non-empty subset of {}",
            py_repr_tuple(&KINDS)
        ));
    }
    if let Some(n) = opts.n_parts {
        if !(1..=MAX_PARTS).contains(&n) {
            return Err(format!("n_parts must be 1..={MAX_PARTS}"));
        }
    }
    let language_pool: Vec<String> = match &opts.languages {
        Some(l) => l.clone(),
        None => LANGUAGES.iter().map(|s| s.to_string()).collect(),
    };
    if language_pool.is_empty()
        || language_pool
            .iter()
            .any(|l| !LANGUAGES.contains(&l.as_str()))
    {
        return Err(format!(
            "languages must be a non-empty subset of {}",
            py_repr_tuple(&LANGUAGES)
        ));
    }
    let symbol_pool: Vec<String> = match &opts.symbols {
        Some(s) => s.clone(),
        None => SYMBOL_PALETTE.iter().map(|s| s.to_string()).collect(),
    };
    if symbol_pool.is_empty() {
        return Err("symbols alphabet must be non-empty".into());
    }
    for sym in &symbol_pool {
        validate_symbol(sym, "symbol")?;
    }
    let mut rng = PyRandom::new(seed);
    let mut last_error: Option<String> = None;
    for _attempt in 0..200 {
        let n = match opts.n_parts {
            Some(n) => n,
            None => {
                // rng.choices((1,2,3,4,5), weights=(1,3,4,3,2))[0]:
                // cumdist [1,4,8,11,13], bisect_right(cumdist,
                // random()*13).
                let x = rng.random() * 13.0;
                let cum = [1.0f64, 4.0, 8.0, 11.0, 13.0];
                let idx = cum.iter().filter(|c| **c <= x).count();
                [1usize, 2, 3, 4, 5][idx.min(4)]
            }
        };
        let mut chosen: Vec<String> = (0..n).map(|_| rng.choice(&kind_pool).clone()).collect();
        let distinct_pool: BTreeSet<&String> = kind_pool.iter().collect();
        let distinct_chosen: BTreeSet<&String> = chosen.iter().collect();
        if n >= 2 && distinct_pool.len() >= 2 && distinct_chosen.len() == 1 {
            let others: Vec<String> = kind_pool
                .iter()
                .filter(|k| *k != &chosen[0])
                .cloned()
                .collect();
            let last = chosen.len() - 1;
            chosen[last] = rng.choice(&others).clone();
        }
        let part_symbols: Vec<String> = (0..n).map(|_| rng.choice(&symbol_pool).clone()).collect();
        let mut specs: Vec<PartSpec> = Vec::new();
        for (i, kind) in chosen.iter().enumerate() {
            specs.push(random_part(
                &mut rng,
                kind,
                &part_symbols[i],
                &language_pool,
                None,
            ));
        }
        // Language mixing across scripts when both are allowed.
        let linguistic: Vec<usize> = specs
            .iter()
            .enumerate()
            .filter(|(_, sp)| matches!(sp.kind.as_str(), "letter" | "word" | "text"))
            .map(|(i, _)| i)
            .collect();
        if linguistic.len() >= 2
            && language_pool.iter().any(|l| l == "ar")
            && language_pool.iter().any(|l| l == "en" || l == "de")
        {
            let langs: Vec<Option<String>> = linguistic
                .iter()
                .map(|&i| specs[i].language.clone())
                .collect();
            let latin: Vec<String> = language_pool
                .iter()
                .filter(|l| *l == "en" || *l == "de")
                .cloned()
                .collect();
            if !langs.iter().any(|l| l.as_deref() == Some("ar")) {
                let i = *linguistic.last().unwrap();
                let (kind, symbol) = (specs[i].kind.clone(), specs[i].symbol.clone());
                specs[i] = random_part(&mut rng, &kind, &symbol, &language_pool, Some("ar"));
            } else if langs.iter().all(|l| l.as_deref() == Some("ar")) {
                let i = *linguistic.last().unwrap();
                let (kind, symbol) = (specs[i].kind.clone(), specs[i].symbol.clone());
                // Python evaluates rng.choice(latin) before the call.
                let forced = rng.choice(&latin).clone();
                specs[i] = random_part(&mut rng, &kind, &symbol, &language_pool, Some(&forced));
            }
        }
        for (i, spec) in specs.iter_mut().enumerate() {
            if i == 0 {
                if rng.random() < 0.18 {
                    spec.relation = Some("inside_frame".into());
                }
            } else if i >= 2 && rng.random() < 0.12 {
                spec.relation = Some("between".into());
                spec.anchor = Some(0);
                spec.anchor2 = Some(i as i64 - 1);
            } else {
                let rel = rng
                    .choice(&[
                        "below",
                        "below",
                        "right",
                        "above",
                        "left",
                        "beside",
                        "touching",
                        "inside_frame",
                        "interleaved",
                        "shared_border",
                        "overlap_bbox",
                        "connected",
                    ])
                    .to_string();
                spec.relation = Some(rel);
                spec.anchor = Some(rng.randrange(i as i64));
            }
        }
        let comp = match assemble(
            &specs,
            seed,
            &format!("compositional-{seed}"),
            opts.width,
            opts.height,
            opts.padding,
            &opts.color,
            opts.certify,
            opts.public_count,
        ) {
            Ok(c) => c,
            Err(e) => {
                last_error = Some(e);
                continue;
            }
        };
        // Prefer an arithmetic answer appearing nowhere in the
        // full prompt, coordinates included.
        let answers: Vec<String> = comp
            .parts
            .iter()
            .filter(|p| p.kind == "arithmetic")
            .filter_map(|p| p.answer_text.clone())
            .collect();
        if answers
            .iter()
            .any(|a| standalone_number_present(a, comp.prompt()))
        {
            last_error = Some("arithmetic answer coincides with a prompt number; redraw".into());
            continue;
        }
        return Ok(comp);
    }
    Err(format!(
        "no compositional task for seed {seed} fits {}x{} after 200 draws: {}",
        opts.width
            .map(|w| w.to_string())
            .unwrap_or_else(|| "None".into()),
        opts.height
            .map(|h| h.to_string())
            .unwrap_or_else(|| "None".into()),
        last_error.unwrap_or_default()
    ))
}

/// Custom multi-part composition from an explicit spec list.
/// Validates kinds, glyphs, relations, anchors, symbols,
/// arithmetic, and ink overlap; ambiguous or unsupported specs are
/// rejected, never silently repaired.
pub fn generate_compositional_custom(
    parts: &[PartSpec],
    seed: u64,
    opts: &CompositionalOptions,
) -> Result<CompositionalTask, String> {
    if parts.is_empty() {
        return Err("custom composition needs at least one part".into());
    }
    assemble(
        parts,
        seed,
        &format!("compositional-custom-{seed}"),
        opts.width,
        opts.height,
        opts.padding,
        &opts.color,
        opts.certify,
        opts.public_count,
    )
}

/// Custom composition from JSON part dicts.
pub fn generate_compositional_custom_json(
    parts: &[JsonValue],
    seed: u64,
    opts: &CompositionalOptions,
) -> Result<CompositionalTask, String> {
    let mut specs = Vec::new();
    for entry in parts {
        specs.push(PartSpec::from_dict(entry)?);
    }
    generate_compositional_custom(&specs, seed, opts)
}

// ---------------------------------------------------------------------------
// Distinctness measurement + parameter counting
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
/// Distinctness record (see the module documentation).
pub struct Distinctness {
    /// Number of seeds.
    pub n_seeds: usize,
    /// Distinct ideal drawings.
    pub distinct_ideals: usize,
    /// Distinct prompts.
    pub distinct_prompts: usize,
    /// Ideal collisions.
    pub ideal_collisions: usize,
    /// Prompt collisions.
    pub prompt_collisions: usize,
}

/// Generate `n_seeds` tasks and count distinct ideals / prompts.
/// Empirical measurement, not a proof; fixed-parameter corners DO
/// collide. Certification defaults off here (Python sets
/// certify=False unless overridden -- pass opts.certify=true to
/// override; note Python's setdefault means the caller's explicit
/// certify wins, so this function forces certify off only when
/// `force_no_certify` semantics are wanted: we mirror by using
/// opts as given but the CLI/tests pass certify=false).
pub fn measure_distinctness(
    n_seeds: usize,
    start_seed: u64,
    opts: &CompositionalOptions,
) -> Result<Distinctness, String> {
    if n_seeds > 100_000 {
        return Err(format!(
            "distinctness measurement is capped at 100000 seeds, got {n_seeds}"
        ));
    }
    let end_seed = start_seed
        .checked_add(n_seeds as u64)
        .ok_or_else(|| "seed range overflows".to_string())?;
    let mut ideals: BTreeSet<(usize, usize, String)> = BTreeSet::new();
    let mut prompts: BTreeSet<String> = BTreeSet::new();
    for seed in start_seed..end_seed {
        let comp = generate_compositional_task(seed, opts)?;
        let digest = sha256_hex(comp.plain_rows().join("\n").as_bytes());
        ideals.insert((comp.task.width, comp.task.height, digest));
        prompts.insert(comp.prompt().to_string());
    }
    Ok(Distinctness {
        n_seeds,
        distinct_ideals: ideals.len(),
        distinct_prompts: prompts.len(),
        ideal_collisions: n_seeds - ideals.len(),
        prompt_collisions: n_seeds - prompts.len(),
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
/// Parameter space estimate record (see the module documentation).
pub struct ParameterSpaceEstimate {
    /// Per-kind choices.
    pub per_kind_choices: Vec<(String, u64)>,
    /// Part-count choices.
    pub n_parts_choices: u64,
    /// Relation choices per part.
    pub relation_choices_per_part: u64,
    /// Symbol choices.
    pub symbol_choices: u64,
    /// Three-part skeleton combinations.
    pub three_part_skeleton_combinations: u64,
    /// Note.
    pub note: String,
}

/// Counting estimate of the generator's parameter space (exact
/// choice-set counts; combinations, NOT proven-distinct ideals).
pub fn parameter_space_estimate() -> ParameterSpaceEstimate {
    let letter_choices = (LATIN_LETTERS.len() + arabic_glyphs().len()) as u64;
    let arithmetic_choices: u64 =
        88 * 88 + 899 * 899 + (201..1000i64).map(|a| (a - 101) as u64).sum::<u64>();
    let motif_choices = (MOTIFS.len() * 6 * 4) as u64;
    let per_kind: Vec<(String, u64)> = vec![
        ("letter".into(), letter_choices),
        ("word".into(), words().len() as u64),
        ("number".into(), 90 + 900 + 9000),
        ("arithmetic".into(), arithmetic_choices),
        ("text".into(), texts().len() as u64),
        ("motif".into(), motif_choices),
    ];
    let get = |k: &str| per_kind.iter().find(|(n, _)| n == k).unwrap().1;
    let relations: u64 = 12;
    let symbols = SYMBOL_PALETTE.len() as u64;
    let skeleton = get("word")
        * get("arithmetic")
        * get("motif")
        * relations.pow(2)
        * 2
        * symbols
        * (symbols - 1)
        * (symbols - 2);
    ParameterSpaceEstimate {
        per_kind_choices: per_kind,
        n_parts_choices: 5,
        relation_choices_per_part: relations,
        symbol_choices: symbols,
        three_part_skeleton_combinations: skeleton,
        note: "parameter combinations, not proven-distinct ideals; seeds are unbounded and n_parts / grid size / operand ranges in custom specs are unbounded, so the space is infinite (lean/Infinitude.lean)".into(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn seed_task_joint_verify() {
        let comp = generate_compositional_task(7, &CompositionalOptions::default()).unwrap();
        assert!(comp.task.unique);
        assert_eq!(leak_check_compositional(&comp), Vec::<String>::new());
        let ideal = comp.plain_rows().join("\n");
        let r = comp.verify_compositional_answer(&ideal);
        assert_eq!(r.verdict(), 1.0);
        assert!(r.wrong_parts().is_empty());
        // Mutant: joint verdict 0.
        let mut rows: Vec<Vec<char>> = comp
            .plain_rows()
            .iter()
            .map(|r| r.chars().collect())
            .collect();
        'outer: for row in rows.iter_mut() {
            for cell in row.iter_mut() {
                if *cell != '.' {
                    *cell = '.';
                    break 'outer;
                }
            }
        }
        let mutant: Vec<String> = rows.iter().map(|r| r.iter().collect()).collect();
        let r = comp.verify_compositional_answer(&mutant.join("\n"));
        assert_eq!(r.verdict(), 0.0);
        assert!(!r.wrong_parts().is_empty());
    }

    #[test]
    fn deterministic_seed() {
        let a = generate_compositional_task(
            42,
            &CompositionalOptions {
                certify: false,
                ..Default::default()
            },
        )
        .unwrap();
        let b = generate_compositional_task(
            42,
            &CompositionalOptions {
                certify: false,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(a.prompt(), b.prompt());
        assert_eq!(a.plain_rows(), b.plain_rows());
        assert!(!a.task.unique);
    }

    #[test]
    fn custom_parts_all_relations_smoke() {
        // Explicit composition: word, arithmetic below, motif right
        // of arithmetic, letter inside frame below motif.
        let mut word = PartSpec::new("word");
        word.text = Some("STAR".into());
        word.language = Some("en".into());
        let mut arith = PartSpec::new("arithmetic");
        arith.a = Some(47);
        arith.b = Some(58);
        arith.op = "+".into();
        arith.relation = Some("below".into());
        arith.symbol = "+".into();
        let mut motif = PartSpec::new("motif");
        motif.motif = Some("diamond".into());
        motif.width = Some(13);
        motif.height = Some(9);
        motif.relation = Some("right".into());
        motif.symbol = "*".into();
        let mut letter = PartSpec::new("letter");
        letter.text = Some("ي".into());
        letter.dot_symbol = Some("-".into());
        letter.relation = Some("inside_frame".into());
        letter.anchor = Some(2);
        letter.symbol = "=".into();
        let comp = generate_compositional_custom(
            &[word, arith, motif, letter],
            0,
            &CompositionalOptions::default(),
        )
        .unwrap();
        assert!(comp.task.unique);
        assert_eq!(comp.parts.len(), 4);
        assert_eq!(comp.parts[1].answer_text.as_deref(), Some("105"));
        assert!(!comp.prompt().contains("105"));
        let ideal = comp.plain_rows().join("\n");
        assert_eq!(comp.verify_compositional_answer(&ideal).verdict(), 1.0);
    }

    #[test]
    fn prompt_dot_block_and_conventions_per_part() {
        let opts = CompositionalOptions {
            certify: false,
            ..Default::default()
        };
        // Undotted Arabic word with a configured dot symbol: the
        // prompt must not promise dots (stored field unchanged).
        let mut p = PartSpec::new("word");
        p.text = Some("سلام".into());
        p.language = Some("ar".into());
        p.dot_symbol = Some("-".into());
        let comp = generate_compositional_custom(&[p], 0, &opts).unwrap();
        assert_eq!(comp.parts[0].dot_symbol.as_deref(), Some("-"));
        assert!(!comp.prompt().contains("for dots"), "{}", comp.prompt());
        assert!(
            comp.prompt()
                .contains("there are no dot cells in this part"),
            "{}",
            comp.prompt()
        );
        assert!(
            comp.prompt().contains("composition block is exactly"),
            "{}",
            comp.prompt()
        );
        assert!(
            comp.prompt().contains("ink need not touch"),
            "{}",
            comp.prompt()
        );
        assert!(
            !comp.prompt().contains("bounding box is exactly"),
            "{}",
            comp.prompt()
        );
        assert!(comp.prompt().contains("right to left"), "{}", comp.prompt());
        assert!(
            comp.prompt().contains("isolated forms"),
            "{}",
            comp.prompt()
        );
        assert!(
            comp.prompt().contains("scale factor is one"),
            "{}",
            comp.prompt()
        );
        // Dotted Arabic word with no dot symbol: merged dots stated.
        let mut p = PartSpec::new("word");
        p.text = Some("كتاب".into());
        p.language = Some("ar".into());
        let comp = generate_compositional_custom(&[p], 0, &opts).unwrap();
        assert!(
            comp.prompt().contains("not distinguished from body cells"),
            "{}",
            comp.prompt()
        );
        // Motif: exact geometry stated, no glyph scale claimed.
        let mut p = PartSpec::new("motif");
        p.motif = Some("diamond".into());
        p.width = Some(13);
        p.height = Some(9);
        p.dot_symbol = Some("-".into());
        let comp = generate_compositional_custom(&[p], 0, &opts).unwrap();
        assert!(
            comp.prompt().contains("Motif geometry:"),
            "{}",
            comp.prompt()
        );
        assert!(
            comp.prompt().contains("thirty-four hundredths"),
            "{}",
            comp.prompt()
        );
        assert!(!comp.prompt().contains("scale factor"), "{}", comp.prompt());
        assert!(!comp.prompt().contains("for dots"), "{}", comp.prompt());
    }

    #[test]
    fn seed_prompts_never_promise_absent_dots() {
        let opts = CompositionalOptions {
            certify: false,
            ..Default::default()
        };
        for seed in 0..30u64 {
            let comp = generate_compositional_task(seed, &opts).unwrap();
            assert!(
                !comp.prompt().contains("bounding box is exactly"),
                "seed {seed}: {}",
                comp.prompt()
            );
            // Every "for dots" promise belongs to a part that
            // really has dot-token cells.
            let promises = comp.prompt().matches("for dots").count();
            let dotted_parts = comp
                .parts
                .iter()
                .filter(|p| {
                    p.internal_dot
                        .as_ref()
                        .is_some_and(|idot| p.ink.values().any(|tok| tok == idot))
                })
                .count();
            assert_eq!(promises, dotted_parts, "seed {seed}: {}", comp.prompt());
        }
    }

    fn replace_first(text: &str, from: char, to: char) -> String {
        let mut done = false;
        text.chars()
            .map(|c| {
                if c == from && !done {
                    done = true;
                    to
                } else {
                    c
                }
            })
            .collect()
    }

    fn mismatches(result: &CompositionalResult) -> usize {
        result.write.content_cells_total - result.write.content_cells_matching
    }

    fn replace_in_block(comp: &CompositionalTask, part: usize, from: char, to: char) -> String {
        let (x0, y0, x1, y1) = comp.parts[part].bbox;
        let mut rows: Vec<Vec<char>> = comp
            .plain_rows()
            .iter()
            .map(|r| r.chars().collect())
            .collect();
        let mut done = false;
        for y in y0..=y1 {
            for x in x0..=x1 {
                if !done && rows[y as usize][x as usize] == from {
                    rows[y as usize][x as usize] = to;
                    done = true;
                }
            }
        }
        assert!(done, "no {from} cell in part {part} block");
        rows.iter()
            .map(|r| r.iter().collect::<String>())
            .collect::<Vec<_>>()
            .join("\n")
    }

    #[test]
    fn no_dot_part_dot_symbol_is_form_and_content_error() {
        // Adversarial (2026-12-20 sibling verify fix): a part
        // with a configured dot symbol but no dot ink. The prompt
        // promises only the body symbol and says there are no dot
        // cells in this part; before the fix a '-' cell was
        // accepted as an allowed symbol (no form issue, full form
        // score). Now it must be both form and content error.
        let opts = CompositionalOptions {
            certify: false,
            ..Default::default()
        };
        let mut p = PartSpec::new("word");
        p.text = Some("سلام".into());
        p.language = Some("ar".into());
        p.dot_symbol = Some("-".into());
        let comp = generate_compositional_custom(&[p], 0, &opts).unwrap();
        assert_eq!(comp.parts[0].dot_symbol.as_deref(), Some("-"));
        assert!(comp
            .prompt()
            .contains("there are no dot cells in this part"));
        let ideal = comp.plain_rows().join("\n");
        assert!(ideal.contains('#') && !ideal.contains('-'));

        // Exact ideal still passes cleanly.
        let result = comp.verify_compositional_answer(&ideal);
        assert_eq!(result.verdict(), 1.0);
        assert!(result.form_issues.is_empty());
        assert_eq!(mismatches(&result), 0);

        // One body cell drawn with the dot symbol.
        let answer = replace_first(&ideal, '#', '-');
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(result.write.result, 0.0);
        assert_eq!(mismatches(&result), 1, "content error counted");
        assert_eq!(result.form_issues.len(), 1);
        assert!(
            result.form_issues[0].contains("symbol '-' not allowed"),
            "{:?}",
            result.form_issues
        );
        assert!(result.write.form_score < 1.0);

        // Dot symbol as extra ink on background: kept in the
        // drawing, so the extra ink counts as content error too.
        let answer = replace_first(&ideal, '.', '-');
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), 1, "extra ink counted");
        assert_eq!(result.form_issues.len(), 1);
        assert!(result.form_issues[0].contains("symbol '-' not allowed"));

        // Every body cell drawn with the dot symbol.
        let body_cells = ideal.matches('#').count();
        assert!(body_cells > 1);
        let answer = ideal.replace('#', "-");
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), body_cells);
        assert_eq!(result.form_issues.len(), body_cells);

        // Same for a motif part with a configured dot symbol
        // (motifs never have dot ink).
        let mut p = PartSpec::new("motif");
        p.motif = Some("diamond".into());
        p.width = Some(13);
        p.height = Some(9);
        p.dot_symbol = Some("-".into());
        let comp = generate_compositional_custom(&[p], 0, &opts).unwrap();
        let ideal = comp.plain_rows().join("\n");
        assert_eq!(comp.verify_compositional_answer(&ideal).verdict(), 1.0);
        let answer = replace_first(&ideal, '#', '-');
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), 1);
        assert_eq!(result.form_issues.len(), 1);
        assert!(result.form_issues[0].contains("symbol '-' not allowed"));

        // Hand-mutated stored fields: dot symbol configured but
        // no internal dot token. Still form + content error.
        let mut p = PartSpec::new("word");
        p.text = Some("سلام".into());
        p.language = Some("ar".into());
        p.dot_symbol = Some("-".into());
        let mut comp = generate_compositional_custom(&[p], 0, &opts).unwrap();
        comp.parts[0].internal_dot = None;
        let ideal = comp.plain_rows().join("\n");
        let answer = replace_first(&ideal, '.', '-');
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), 1);
        assert_eq!(result.form_issues.len(), 1);
    }

    #[test]
    fn dotted_part_passes_and_mixed_parts_dot_confined_to_dotted_part() {
        let opts = CompositionalOptions {
            certify: false,
            ..Default::default()
        };
        // Genuine dotted part: '-' is promised, exact ideal
        // passes; body/dot confusion is a pure content error.
        let mut p = PartSpec::new("word");
        p.text = Some("كتاب".into());
        p.language = Some("ar".into());
        p.dot_symbol = Some("-".into());
        let comp = generate_compositional_custom(&[p], 0, &opts).unwrap();
        assert!(comp.prompt().contains("for dots"));
        let ideal = comp.plain_rows().join("\n");
        assert!(ideal.contains('#') && ideal.contains('-'));
        let result = comp.verify_compositional_answer(&ideal);
        assert_eq!(result.verdict(), 1.0);
        assert!(result.form_issues.is_empty());
        assert_eq!(mismatches(&result), 0);
        for (from, to) in [('-', '#'), ('#', '-'), ('.', '-')] {
            let answer = replace_first(&ideal, from, to);
            let result = comp.verify_compositional_answer(&answer);
            assert_eq!(result.verdict(), 0.0, "{from}->{to}");
            assert_eq!(mismatches(&result), 1, "{from}->{to}");
            assert!(
                result.form_issues.is_empty(),
                "{from}->{to}: {:?}",
                result.form_issues
            );
        }
        // Full body/dot swap: every filled cell mismatches.
        let filled = ideal.matches(['#', '-']).count();
        let answer: String = ideal
            .chars()
            .map(|c| match c {
                '#' => '-',
                '-' => '#',
                other => other,
            })
            .collect();
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), filled);
        assert!(result.form_issues.is_empty());

        // Mixed composition: part 0 undotted, part 1 dotted, both
        // configured with dot symbol '-'. The prompt promises
        // '-' only for part 1, so a '-' cell inside part 0's
        // block is a form issue even though '-' is promised
        // elsewhere in the same composition.
        let mut undotted = PartSpec::new("word");
        undotted.text = Some("سلام".into());
        undotted.language = Some("ar".into());
        undotted.dot_symbol = Some("-".into());
        let mut dotted = PartSpec::new("word");
        dotted.text = Some("كتاب".into());
        dotted.language = Some("ar".into());
        dotted.dot_symbol = Some("-".into());
        dotted.relation = Some("below".into());
        dotted.anchor = Some(0);
        let comp = generate_compositional_custom(&[undotted, dotted], 0, &opts).unwrap();
        assert!(comp
            .prompt()
            .contains("there are no dot cells in this part"));
        assert!(comp.prompt().contains("for dots"));
        let ideal = comp.plain_rows().join("\n");
        let result = comp.verify_compositional_answer(&ideal);
        assert_eq!(result.verdict(), 1.0);
        assert!(result.form_issues.is_empty());
        assert_eq!(mismatches(&result), 0);

        // Dot symbol substituted into the undotted part.
        let answer = replace_in_block(&comp, 0, '#', '-');
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), 1);
        assert_eq!(result.form_issues.len(), 1);
        assert!(
            result.form_issues[0].contains("symbol '-' not allowed"),
            "{:?}",
            result.form_issues
        );
        assert!(!result.per_part[0].correct);
        assert!(result.per_part[1].correct);

        // Dot symbol substituted into the dotted part: allowed
        // symbol there, pure content error.
        let answer = replace_in_block(&comp, 1, '#', '-');
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), 1);
        assert!(result.form_issues.is_empty(), "{:?}", result.form_issues);
        assert!(result.per_part[0].correct);
        assert!(!result.per_part[1].correct);

        // Extra dot ink outside every part's block: allowed
        // symbol (promised for part 1), pure content error.
        assert!(ideal.starts_with('.'));
        let answer = replace_first(&ideal, '.', '-');
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), 1);
        assert!(result.form_issues.is_empty(), "{:?}", result.form_issues);

        // A part whose BODY symbol is another part's unpromised
        // dot symbol: the exact ideal still passes (body cells
        // in their own block), but that symbol inside the
        // undotted part's block is a form issue.
        let mut body_dash = PartSpec::new("word");
        body_dash.text = Some("STAR".into());
        body_dash.language = Some("en".into());
        body_dash.symbol = "-".into();
        let mut undotted = PartSpec::new("word");
        undotted.text = Some("سلام".into());
        undotted.language = Some("ar".into());
        undotted.dot_symbol = Some("-".into());
        undotted.relation = Some("below".into());
        undotted.anchor = Some(0);
        let comp = generate_compositional_custom(&[body_dash, undotted], 0, &opts).unwrap();
        let ideal = comp.plain_rows().join("\n");
        assert!(ideal.contains('-') && ideal.contains('#'));
        let result = comp.verify_compositional_answer(&ideal);
        assert_eq!(result.verdict(), 1.0);
        assert!(result.form_issues.is_empty(), "{:?}", result.form_issues);
        let answer = replace_in_block(&comp, 1, '#', '-');
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), 1);
        assert_eq!(result.form_issues.len(), 1);
        assert!(result.form_issues[0].contains("symbol '-' not allowed"));
    }

    #[test]
    fn dot_equals_body_never_passes_and_seed_ideals_still_pass() {
        let opts = CompositionalOptions {
            certify: false,
            ..Default::default()
        };
        // Dot symbol == body symbol: generation rejects it.
        let mut p = PartSpec::new("word");
        p.text = Some("كتاب".into());
        p.language = Some("ar".into());
        p.dot_symbol = Some("#".into());
        let e = generate_compositional_custom(&[p], 0, &opts).unwrap_err();
        assert!(e.contains("must differ"), "{e}");

        // Hand-mutated to dot == body on a dotted part: the
        // all-body-symbol rendering of the ideal must not pass;
        // every dot cell is a content mismatch.
        let mut p = PartSpec::new("word");
        p.text = Some("كتاب".into());
        p.language = Some("ar".into());
        p.dot_symbol = Some("-".into());
        let mut comp = generate_compositional_custom(&[p], 0, &opts).unwrap();
        let dot_cells = comp.plain_rows().join("\n").matches('-').count();
        assert!(dot_cells > 0);
        comp.parts[0].dot_symbol = Some(comp.parts[0].symbol.clone());
        let answer = comp.plain_rows().join("\n");
        assert!(!answer.contains('-'));
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), dot_cells);

        // On a no-dot part dot == body is just the body symbol:
        // the exact ideal still passes (merged equivalence).
        let mut p = PartSpec::new("word");
        p.text = Some("سلام".into());
        p.language = Some("ar".into());
        p.dot_symbol = Some("-".into());
        let mut comp = generate_compositional_custom(&[p], 0, &opts).unwrap();
        comp.parts[0].dot_symbol = Some(comp.parts[0].symbol.clone());
        let ideal = comp.plain_rows().join("\n");
        let result = comp.verify_compositional_answer(&ideal);
        assert_eq!(result.verdict(), 1.0);
        assert!(result.form_issues.is_empty());

        // Hand-mutated internal dot token == internal body token
        // on a dotted part: the distinct plain dot symbol is no
        // longer promised, so each dot cell is a form issue and
        // the verdict cannot pass through this path.
        let mut p = PartSpec::new("word");
        p.text = Some("كتاب".into());
        p.language = Some("ar".into());
        p.dot_symbol = Some("-".into());
        let mut comp = generate_compositional_custom(&[p], 0, &opts).unwrap();
        let ideal = comp.plain_rows().join("\n");
        let dot_cells = ideal.matches('-').count();
        comp.parts[0].internal_dot = Some(comp.parts[0].internal_symbol.clone());
        let result = comp.verify_compositional_answer(&ideal);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(result.form_issues.len(), dot_cells);

        // Seed sweep guard: every generated task's exact ideal
        // still passes with no form issues under the stricter
        // acceptance (mixed symbols, dotted and undotted parts).
        for seed in 0..30u64 {
            let comp = generate_compositional_task(seed, &opts).unwrap();
            let ideal = comp.plain_rows().join("\n");
            let result = comp.verify_compositional_answer(&ideal);
            assert_eq!(result.verdict(), 1.0, "seed {seed}");
            assert!(
                result.form_issues.is_empty(),
                "seed {seed}: {:?}",
                result.form_issues
            );
            assert_eq!(mismatches(&result), 0, "seed {seed}");
        }
    }

    #[test]
    fn unknown_symbol_counts_as_content_mismatch() {
        // Adversarial (2026-12-20 unknown-symbol residual,
        // mirroring semantic.rs): a wholly unknown symbol (neither
        // any part's body nor any part's configured dot) was
        // dropped from the drawing with a form issue, so extra
        // unknown ink on background counted as content error 0
        // (verdict was already 0). Now the cell is kept under a
        // sentinel token distinct from every part's internal
        // tokens: exactly one content mismatch plus one form
        // issue per unknown cell, whether it is extra ink or
        // replaces ideal ink. Tightening only.
        let opts = CompositionalOptions {
            certify: false,
            ..Default::default()
        };
        let mut p = PartSpec::new("word");
        p.text = Some("سلام".into());
        p.language = Some("ar".into());
        p.dot_symbol = Some("-".into());
        let comp = generate_compositional_custom(&[p], 0, &opts).unwrap();
        let ideal = comp.plain_rows().join("\n");
        assert!(ideal.contains('#') && !ideal.contains('-'));
        let body_cells = ideal.matches('#').count();
        let background_cells = ideal.matches('.').count();
        assert!(body_cells > 1 && background_cells > body_cells);

        // Exact ideal still passes cleanly.
        let result = comp.verify_compositional_answer(&ideal);
        assert_eq!(result.verdict(), 1.0);
        assert!(result.form_issues.is_empty());
        assert_eq!(mismatches(&result), 0);

        // One unknown cell as extra ink on background: counted,
        // exactly like allowed-symbol extra ink in content.
        let answer = replace_first(&ideal, '.', 'X');
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(result.write.result, 0.0);
        assert_eq!(mismatches(&result), 1, "extra unknown ink counted");
        assert_eq!(result.form_issues.len(), 1);
        assert!(
            result.form_issues[0].contains("symbol 'X' not allowed"),
            "{:?}",
            result.form_issues
        );
        assert!(result.write.form_score < 1.0);
        let allowed_extra = comp.verify_compositional_answer(&replace_first(&ideal, '.', '#'));
        assert!(allowed_extra.form_issues.is_empty());
        assert_eq!(
            mismatches(&result),
            mismatches(&allowed_extra),
            "unknown extra ink costs the same content as allowed extra ink"
        );

        // One unknown cell replacing body ink: was already one
        // content mismatch (dropped cell read as empty), stays
        // exactly one, never two.
        let answer = replace_first(&ideal, '#', 'X');
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), 1);
        assert_eq!(result.form_issues.len(), 1);
        assert!(result.form_issues[0].contains("symbol 'X' not allowed"));
        assert!(!result.per_part[0].correct);

        // Extra plus replacement together: two of each.
        let answer = replace_first(&replace_first(&ideal, '.', 'X'), '#', 'X');
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), 2);
        assert_eq!(result.form_issues.len(), 2);

        // Unknown ink on every background cell: every such cell
        // mismatches (before the fix this read as content error
        // 0 with the exact body ink present).
        let answer = ideal.replace('.', "X");
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(result.write.result, 0.0);
        assert_eq!(mismatches(&result), background_cells);
        assert_eq!(result.form_issues.len(), background_cells);
        assert!(!result.per_part[0].correct);

        // Every body cell unknown: every filled cell mismatches.
        let answer = ideal.replace('#', "X");
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), body_cells);
        assert_eq!(result.form_issues.len(), body_cells);

        // Unknown characters that are not valid engine tokens
        // (space, tab, delimiters, alias letters) behave the
        // same as extra ink and as substitution.
        for ch in [' ', '\t', ',', ':', ';', '|', 'e', 'q'] {
            for from in ['.', '#'] {
                let answer = replace_first(&ideal, from, ch);
                let result = comp.verify_compositional_answer(&answer);
                assert_eq!(result.verdict(), 0.0, "{ch:?} over {from}");
                assert_eq!(mismatches(&result), 1, "{ch:?} over {from}");
                assert_eq!(result.form_issues.len(), 1, "{ch:?} over {from}");
            }
        }

        // Dotted part: unknown replacing a dot cell, replacing a
        // body cell, and as extra ink are each one content
        // mismatch plus one form issue; exact ideal passes.
        let mut p = PartSpec::new("word");
        p.text = Some("كتاب".into());
        p.language = Some("ar".into());
        p.dot_symbol = Some("-".into());
        let comp = generate_compositional_custom(&[p], 0, &opts).unwrap();
        let ideal = comp.plain_rows().join("\n");
        assert!(ideal.contains('#') && ideal.contains('-'));
        let result = comp.verify_compositional_answer(&ideal);
        assert_eq!(result.verdict(), 1.0);
        assert!(result.form_issues.is_empty());
        assert_eq!(mismatches(&result), 0);
        for from in ['-', '#', '.'] {
            let answer = replace_first(&ideal, from, 'X');
            let result = comp.verify_compositional_answer(&answer);
            assert_eq!(result.verdict(), 0.0, "X over {from}");
            assert_eq!(mismatches(&result), 1, "X over {from}");
            assert_eq!(result.form_issues.len(), 1, "X over {from}");
            assert!(result.form_issues[0].contains("symbol 'X' not allowed"));
        }
        // Unknown ink on every background cell of the dotted part.
        let background_cells = ideal.matches('.').count();
        let answer = ideal.replace('.', "X");
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), background_cells);
        assert_eq!(result.form_issues.len(), background_cells);

        // Mixed composition: an unknown symbol is a form issue in
        // every position -- inside the undotted part's block,
        // inside the dotted part's block (over a dot cell), and
        // outside every block (unlike a promised dot symbol
        // outside the blocks, which is a pure content error).
        let mut undotted = PartSpec::new("word");
        undotted.text = Some("سلام".into());
        undotted.language = Some("ar".into());
        undotted.dot_symbol = Some("-".into());
        let mut dotted = PartSpec::new("word");
        dotted.text = Some("كتاب".into());
        dotted.language = Some("ar".into());
        dotted.dot_symbol = Some("-".into());
        dotted.relation = Some("below".into());
        dotted.anchor = Some(0);
        let comp = generate_compositional_custom(&[undotted, dotted], 0, &opts).unwrap();
        let ideal = comp.plain_rows().join("\n");
        let result = comp.verify_compositional_answer(&ideal);
        assert_eq!(result.verdict(), 1.0);
        assert!(result.form_issues.is_empty());
        assert_eq!(mismatches(&result), 0);

        let answer = replace_in_block(&comp, 0, '#', 'X');
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), 1);
        assert_eq!(result.form_issues.len(), 1);
        assert!(!result.per_part[0].correct);
        assert!(result.per_part[1].correct);

        let answer = replace_in_block(&comp, 1, '-', 'X');
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), 1);
        assert_eq!(result.form_issues.len(), 1);
        assert!(result.per_part[0].correct);
        assert!(!result.per_part[1].correct);

        assert!(ideal.starts_with('.'));
        let answer = replace_first(&ideal, '.', 'X');
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), 1, "extra unknown ink counted");
        assert_eq!(result.form_issues.len(), 1);
        assert!(result.form_issues[0].contains("symbol 'X' not allowed"));

        // Unknown ink on every background cell of the mixed
        // composition: all of it counts, none is dropped.
        let background_cells = ideal.matches('.').count();
        let answer = ideal.replace('.', "X");
        let result = comp.verify_compositional_answer(&answer);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(mismatches(&result), background_cells);
        assert_eq!(result.form_issues.len(), background_cells);
    }

    #[test]
    fn parameter_estimate() {
        let est = parameter_space_estimate();
        assert_eq!(est.symbol_choices, 10);
        assert!(est.three_part_skeleton_combinations > 0);
    }

    #[test]
    fn malformed_specs_and_corrupt_verify_are_clean() {
        // 2026-12-20 audit: inkless part, arithmetic overflow,
        // absurd motif/grid/padding/colour, stray fields and
        // seed-range overflow are clean errors, never panics
        // or silent acceptance.
        let opts = CompositionalOptions {
            certify: false,
            ..CompositionalOptions::default()
        };
        let mut space = PartSpec::new("letter");
        space.text = Some(" ".into());
        assert!(generate_compositional_custom(&[space], 0, &opts)
            .unwrap_err()
            .contains("no ink"));
        let mut arith = PartSpec::new("arithmetic");
        arith.a = Some(i64::MAX);
        arith.b = Some(1);
        assert!(generate_compositional_custom(&[arith], 0, &opts)
            .unwrap_err()
            .contains("overflows"));
        let mut motif = PartSpec::new("motif");
        motif.width = Some(20_000);
        motif.height = Some(3);
        assert!(generate_compositional_custom(&[motif], 0, &opts).is_err());
        let mut word = PartSpec::new("word");
        word.text = Some("STAR".into());
        word.width = Some(999);
        assert!(generate_compositional_custom(&[word.clone()], 0, &opts)
            .unwrap_err()
            .contains("does not take width"));
        word.width = None;
        for bad in [
            CompositionalOptions {
                padding: i64::MAX,
                ..opts.clone()
            },
            CompositionalOptions {
                width: Some(100_000),
                height: Some(10),
                ..opts.clone()
            },
            CompositionalOptions {
                color: "bad color!".into(),
                ..opts.clone()
            },
        ] {
            assert!(generate_compositional_custom(&[word.clone()], 0, &bad).is_err());
            assert!(generate_compositional_task(0, &bad).is_err());
        }
        // n_parts bounds the seed generator (custom takes an
        // explicit part list, capped in assemble).
        let bad = CompositionalOptions {
            n_parts: Some(300),
            ..opts.clone()
        };
        assert!(generate_compositional_task(0, &bad).is_err());
        assert!(measure_distinctness(2, u64::MAX, &opts).is_err());
        assert!(measure_distinctness(100_001, 0, &opts).is_err());
        // Hand-mutated bbox/colour/ideal/dims score, no panic;
        // empty ideal is not a perfect content score.
        let mut comp = generate_compositional_custom(&[word], 0, &opts).unwrap();
        let ideal = comp.plain_rows().join("\n");
        comp.parts[0].bbox = (0, 0, 9999, 9999);
        let result = comp.verify_compositional_answer(&ideal);
        assert!(!result.per_part[0].correct);
        comp.color = "bad color!".into();
        assert_eq!(comp.verify_compositional_answer(&ideal).verdict(), 0.0);
        comp.color = "red".into();
        for row in comp.task.ideal.cells.iter_mut() {
            for cell in row.iter_mut() {
                *cell = None;
            }
        }
        let blank = vec![".".repeat(comp.task.width); comp.task.height].join("\n");
        let result = comp.verify_compositional_answer(&blank);
        assert_eq!(result.verdict(), 0.0);
        assert_eq!(result.content_score(), 0.0);
        comp.task.width = 0;
        assert_eq!(comp.verify_compositional_answer(&blank).verdict(), 0.0);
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

    #[test]
    fn nested_json_nan_compositional_corrupt_floats() {
        for v in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, 1e308, -1e308] {
            let mut w = WriteResult {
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
            };
            w.result = v;
            w.verdict = v;
            w.test_a = Some(v);
            w.test_b = Some(v);
            w.content_score = v;
            w.form_score = v;
            let result = CompositionalResult {
                write: w,
                per_part: vec![PartDiagnostic {
                    index: 0,
                    kind: "word".to_string(),
                    correct: false,
                    ink_matching: 2,
                    ink_total: 3,
                    cells_matching: 5,
                    cells_total: 6,
                    error_cells: 1,
                }],
                form_issues: Vec::new(),
            };
            let json = result.to_json();
            eprintln!(
                "compositional v={v} bare={} nulls={}",
                nested_bare(&json),
                json.matches("null").count()
            );
            assert_eq!(nested_bare(&json), 0, "{json}");
            // verdict/content/form duplicates + 8 nested write;
            // error rates are integer-derived and stay finite.
            assert_eq!(
                json.matches("null").count(),
                if v.is_finite() { 0 } else { 11 },
                "{json}"
            );
        }
    }

    #[test]
    fn nested_json_valid_fingerprint() {
        let result = CompositionalResult {
            write: WriteResult {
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
            },
            per_part: vec![PartDiagnostic {
                index: 0,
                kind: "word".to_string(),
                correct: false,
                ink_matching: 2,
                ink_total: 3,
                cells_matching: 5,
                cells_total: 6,
                error_cells: 1,
            }],
            form_issues: Vec::new(),
        };
        let json = result.to_json();
        assert_eq!(
            nested_fnv(&json),
            (858, 0x2afed28672ff668a),
            "actual fingerprint for {json}"
        );
    }
}
