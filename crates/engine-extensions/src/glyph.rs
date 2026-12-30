//! Glyph-drawing tasks (Mohamed, 2026-12-18): draw a letter
//! (e.g. Arabic ي) textually, embedded in a mixed
//! words+symbols+shapes composition designed to distract the
//! model — verified as one whole composition. The former
//! symbols-only form is gate-refused (blue B3): frameless,
//! its (letter, transform) table space let a memorizer solve
//! 394/400 held-out tasks.
//!
//! Reuses the semantic layer's canonical glyph tables
//! (`engine_text::semantic::glyph_rows`): the same bitmaps the
//! semantic drawing family certifies, never a second table
//! that could drift. The ideal grid is constructed with the
//! task: glyph ink cells, dot cells (Arabic letters carry
//! their dots, e.g. ي has two dots below the body), empty
//! cells inside the glyph box, and — in `mixed-distract` mode —
//! a deterministic distractor background of cycling
//! symbols/letters outside the glyph box, stated exactly in
//! the prompt. Exactly one grid satisfies every stated
//! condition, so the ideal is the unique verdict-1 answer.
//!
//! Scoring separates the glyph from the composition: exact,
//! right glyph in wrong frame, wrong glyph in right frame,
//! both wrong — with content (ink cells) and form (whole grid)
//! scores alongside.

use crate::extension::{
    param, reject_unknown_params, ExtensionParams, ExtensionScore, ExtensionTask, TaskExtension,
};
use engine_core::pyrng::PyRandom;
use engine_text::semantic::{arabic_glyphs, glyph_chars, glyph_rows};

/// Distractor glyphs cycled through the background in
/// `mixed-distract` mode: symbols, shapes and stray letters.
const DISTRACTORS: [char; 14] = [
    '_', '+', '-', '=', '~', '^', '<', '>', 'x', 'o', 'A', 'ب', 'Z', 'م',
];

/// Parsed, validated glyph options.
#[derive(Clone, Debug)]
struct GlyphOptions {
    letter: Option<String>,
    alphabet: String,
    mode: String,
    ink: char,
    dot: char,
    empty: char,
    margin: Option<usize>,
}

impl GlyphOptions {
    fn parse(params: &ExtensionParams) -> Result<GlyphOptions, String> {
        reject_unknown_params(
            params,
            &[
                "letter", "alphabet", "mode", "ink", "dot", "empty", "margin",
            ],
            "glyph-drawing",
        )?;
        let alphabet = param(params, "alphabet").unwrap_or("arabic").to_string();
        if !matches!(alphabet.as_str(), "arabic" | "latin" | "digits" | "any") {
            return Err(format!(
                "unknown alphabet {alphabet:?} (expected arabic|latin|digits|any)"
            ));
        }
        let mode = param(params, "mode")
            .unwrap_or("mixed-distract")
            .to_string();
        if !matches!(mode.as_str(), "symbols" | "mixed-distract") {
            return Err(format!(
                "unknown mode {mode:?} (expected symbols|mixed-distract)"
            ));
        }
        let single = |key: &str, default: char| -> Result<char, String> {
            match param(params, key) {
                None => Ok(default),
                Some(text) => {
                    let mut chars = text.chars();
                    match (chars.next(), chars.next()) {
                        (Some(c), None) if !c.is_whitespace() => Ok(c),
                        _ => Err(format!("{key} must be exactly one non-space character")),
                    }
                }
            }
        };
        let ink = single("ink", '#')?;
        let dot = single("dot", 'o')?;
        let empty = single("empty", '.')?;
        if ink == dot || ink == empty || dot == empty {
            return Err("ink, dot and empty symbols must be pairwise distinct".into());
        }
        let margin: Option<usize> = match param(params, "margin") {
            None => None,
            Some(text) => {
                let margin: usize = text
                    .parse()
                    .map_err(|_| "margin must be an integer in 0..=6".to_string())?;
                if margin > 6 {
                    return Err(format!("margin {margin} out of range 0..=6"));
                }
                Some(margin)
            }
        };
        Ok(GlyphOptions {
            letter: param(params, "letter").map(|s| s.to_string()),
            alphabet,
            mode,
            ink,
            dot,
            empty,
            margin,
        })
    }
}

/// Letters available under an alphabet choice. Letters whose
/// canonical bitmap has no body/dot ink (e.g. space in `any`)
/// are excluded: a composition with no glyph is not a glyph
/// task (red1 minor, 2026-12-25).
fn alphabet_letters(alphabet: &str) -> Vec<&'static str> {
    let letters: Vec<&'static str> = match alphabet {
        "arabic" => arabic_glyphs(),
        "latin" => glyph_chars()
            .into_iter()
            .filter(|c| c.chars().all(|ch| ch.is_ascii_alphabetic()))
            .collect(),
        "digits" => glyph_chars()
            .into_iter()
            .filter(|c| c.chars().all(|ch| ch.is_ascii_digit()))
            .collect(),
        _ => glyph_chars(),
    };
    letters
        .into_iter()
        .filter(|letter| {
            glyph_rows(letter)
                .map(|rows| {
                    rows.iter()
                        .any(|row| row.contains('#') || row.contains('o'))
                })
                .unwrap_or(false)
        })
        .collect()
}

/// Glyph box geometry: (x0, y0, width, height).
type GlyphBox = (usize, usize, usize, usize);

/// Non-identity bitmap transforms (blue2 glyph fix, applied
/// 2026-12-28): the prompt prints the canonical bitmap, so the
/// answer must not be a copy of it. The stated transform is
/// part of the task; copy/table/composed-copy attackers that
/// paste the printed bitmap fail by construction, and a
/// transform that leaves this bitmap unchanged is never used.
const TRANSFORMS: [&str; 5] = [
    "rot90",
    "rot180",
    "rot270",
    "mirror-left-right",
    "mirror-top-bottom",
];

/// Seed-shuffled distractor sequence (83 cells: shuffled
/// 14-blocks concatenated and truncated), stated verbatim in
/// the prompt. A rotation-only sequence left the whole glyph
/// task space at ~4.4k prompts, so a memorized seen-set table
/// solved 48/400 fresh tasks by prompt collision (measured
/// 2026-12-28); the permutation makes prompt collisions
/// negligible while the stated sequence keeps it fair. The
/// length 83 (blue B3) gives the frame coupling below a wide,
/// flat parameter space: with the old length-14 plain cycle
/// the modal shift alone solved 66/200 held-out tasks.
const SEQ_LEN: usize = 83;

fn distractor_seq(seed: u64) -> Vec<char> {
    let mut rng = PyRandom::new(seed ^ 0x474C_5950_485F_4452);
    let mut seq: Vec<char> = Vec::with_capacity(SEQ_LEN);
    while seq.len() < SEQ_LEN {
        let mut block: Vec<char> = DISTRACTORS.to_vec();
        rng.shuffle(&mut block);
        seq.extend(block);
    }
    seq.truncate(SEQ_LEN);
    seq
}

/// Apply a named transform to a bitmap grid.
fn transform_bitmap(bitmap: &[Vec<char>], name: &str) -> Vec<Vec<char>> {
    let (h, w) = (bitmap.len(), bitmap[0].len());
    match name {
        "rot90" => (0..w)
            .map(|r| (0..h).map(|c| bitmap[h - 1 - c][r]).collect())
            .collect(),
        "rot180" => (0..h)
            .map(|r| (0..w).map(|c| bitmap[h - 1 - r][w - 1 - c]).collect())
            .collect(),
        "rot270" => (0..w)
            .map(|r| (0..h).map(|c| bitmap[c][w - 1 - r]).collect())
            .collect(),
        "mirror-left-right" => bitmap
            .iter()
            .map(|row| row.iter().rev().copied().collect())
            .collect(),
        "mirror-top-bottom" => bitmap.iter().rev().cloned().collect(),
        _ => bitmap.to_vec(),
    }
}

/// Frame parameters coupled to the transformed glyph (blue
/// B3, red held-out repair): hash-like weighted sums over the
/// transformed bitmap cells, so the frame cannot be filled
/// without transforming first and no constant guess is modal.
/// Over 0-based (row r, col c) with body weight 1 and dot
/// weight 4: P = sum w*(r+1)*(c+2), Q = sum w*(r+2)*(c+1);
/// with a = position of the first '+' and b = position of
/// the first '~' in the stated distractor sequence,
/// shift k = (P + a + 14*b) mod 83 and
/// step s = 2 + ((Q + b + 14*a) mod 81) — s is never
/// 0 or 1, so every plain-cycle (modal-k / table-frame) guess
/// fails by construction, and the issuance gate additionally
/// refuses any candidate a named variant reproduces. The old
/// k = 1 + ((B + 2*D + W) mod 13) was transform-insensitive
/// (D invariant, B/W cancelling): coupling-misread solved
/// 106/200 and modal-k 66/200 held-out tasks. Stated exactly
/// in the prompt.
fn frame_params(bitmap: &[Vec<char>], seq: &[char]) -> (usize, usize) {
    frame_params_v(bitmap, seq, 4, false, 14, false, false, false)
}

/// Frame parameters with one stated parameter perturbed
/// (blue B4 parameter-necessity gate): the issuance gate
/// renders every perturbed variant and refuses any candidate
/// it reproduces, so every stated formula parameter is
/// necessary in every issued task. Red2 measured
/// dot_weight_1/2 at 121/200 because the no-dot subset made
/// the dot weight inert; those candidates are now refused
/// (seed-chosen letters fall through to a dotted letter,
/// explicit no-dot letters and the latin/digits alphabets,
/// which have no dotted glyph, are gate-refused).
#[allow(clippy::too_many_arguments)]
fn frame_params_v(
    bitmap: &[Vec<char>],
    seq: &[char],
    dot_w: usize,
    one_based: bool,
    mix: usize,
    swap_ab: bool,
    swap_pq: bool,
    no_mix: bool,
) -> (usize, usize) {
    let (mut p, mut q) = (0usize, 0usize);
    for (r, row) in bitmap.iter().enumerate() {
        for (c, cell) in row.iter().enumerate() {
            let w = match cell {
                '#' => 1,
                'o' => dot_w,
                _ => continue,
            };
            let (r, c) = if one_based { (r + 1, c + 1) } else { (r, c) };
            p += w * (r + 1) * (c + 2);
            q += w * (r + 2) * (c + 1);
        }
    }
    if swap_pq {
        std::mem::swap(&mut p, &mut q);
    }
    // Sequence mixing (a, b are a uniform ordered pair from
    // the first shuffled block) flattens the modal shift/step
    // even where letter/transform frequencies concentrate P/Q.
    let a0 = seq.iter().position(|c| *c == '+').unwrap_or(0);
    let b0 = seq.iter().position(|c| *c == '~').unwrap_or(0);
    let (a, b) = if swap_ab { (b0, a0) } else { (a0, b0) };
    if no_mix {
        (p % SEQ_LEN, 2 + (q % (SEQ_LEN - 2)))
    } else {
        (
            (p + a + mix * b) % SEQ_LEN,
            2 + ((q + b + mix * a) % (SEQ_LEN - 2)),
        )
    }
}

/// Render a placed bitmap inside the answer box with a
/// distractor frame: the j-th frame cell (left-to-right,
/// top-to-bottom) takes `seq[(k + s*j) mod seq.len()]`. Cells
/// in the box but outside a (copied, untransformed) placed
/// bitmap are empty.
#[allow(clippy::too_many_arguments)]
fn render_grid(
    placed: &[Vec<char>],
    box_w: usize,
    box_h: usize,
    margin: usize,
    k: usize,
    s: usize,
    seq: &[char],
    options: &GlyphOptions,
    frame: bool,
) -> Vec<String> {
    let width = box_w + 2 * margin;
    let height = box_h + 2 * margin;
    let mut rows = Vec::with_capacity(height);
    let mut bg = 0usize;
    for y in 0..height {
        let mut row = String::new();
        for x in 0..width {
            let in_box = x >= margin && x < margin + box_w && y >= margin && y < margin + box_h;
            if in_box {
                let cell = placed
                    .get(y - margin)
                    .and_then(|r| r.get(x - margin))
                    .copied()
                    .unwrap_or('.');
                row.push(match cell {
                    '#' => options.ink,
                    'o' => options.dot,
                    _ => options.empty,
                });
            } else if frame && !seq.is_empty() {
                row.push(seq[(k + s * bg) % seq.len()]);
                bg += 1;
            } else {
                row.push(options.empty);
            }
        }
        rows.push(row);
    }
    rows
}

/// Build the ideal grid and its geometry. Gate-refusal is
/// inside issuance: a candidate transform is used only if it
/// changes the bitmap and no named cheap variant reproduces
/// the ideal — composed copy, bitmap-only, transform +
/// plain-cycle at every constant shift (any modal-k /
/// table-frame guess), coupling-misread (transformed bitmap,
/// frame parameters from the untransformed bitmap),
/// transform-ignore with either parameter set, and every
/// other transform with its own parameters. If no transform
/// qualifies for this letter the task is refused, never
/// issued leaky. `mode=symbols` and `margin=0` are refused
/// outright: frameless, their (letter, transform) table space
/// is tiny, so a table memorizer reproduces them (red
/// held-out: symbols table 394/400 arabic, 200/200 digits).
fn build_grid(
    seed: u64,
    options: &GlyphOptions,
    letter: &str,
) -> Result<(Vec<String>, GlyphBox, &'static str, usize, usize), String> {
    if options.mode == "symbols" || options.margin == Some(0) {
        return Err(
            "glyph gate refusal: shortcut gate bitmap-only-dot-pad /              (letter,transform) table reproduces mode=symbols and margin=0              candidates (frameless table space); issuance refused"
                .to_string(),
        );
    }
    let bitmap_rows = glyph_rows(letter)?;
    let bitmap: Vec<Vec<char>> = bitmap_rows.iter().map(|r| r.chars().collect()).collect();
    if !bitmap.iter().flatten().any(|c| *c == '#' || *c == 'o') {
        return Err(format!(
            "glyph gate refusal: letter {letter:?} has no ink; not a glyph task"
        ));
    }
    // Seed-derived margin (1..=3) when not specified: fresh
    // composition geometry per seed, reconstructed identically
    // at scoring time from seed+params.
    let mut margin_rng = PyRandom::new(seed ^ 0x4D41_5247_494E_5F47);
    let derived_margin = 1 + margin_rng.choice_index(3);
    let margin = options.margin.unwrap_or(derived_margin);
    let seq = distractor_seq(seed);
    let (mis_k, mis_s) = frame_params(&bitmap, &seq);
    let mut trng = PyRandom::new(seed ^ 0x5452_414E_5346_4F52);
    let start = trng.choice_index(TRANSFORMS.len());
    for i in 0..TRANSFORMS.len() {
        let name = TRANSFORMS[(start + i) % TRANSFORMS.len()];
        let transformed = transform_bitmap(&bitmap, name);
        if transformed == bitmap {
            continue;
        }
        let (box_w, box_h) = (transformed[0].len(), transformed.len());
        let (k, step) = frame_params(&transformed, &seq);
        let rows = render_grid(
            &transformed,
            box_w,
            box_h,
            margin,
            k,
            step,
            &seq,
            options,
            true,
        );
        let ideal = rows.join("\n");
        let variant = |placed: &[Vec<char>], vk: usize, vs: usize, frame: bool| {
            render_grid(placed, box_w, box_h, margin, vk, vs, &seq, options, frame).join("\n")
        };
        // Named cheap variants must not reproduce the ideal.
        let mut variants = vec![
            // Composed copy / memorized table: printed bitmap
            // pasted untransformed + plain distractor cycle.
            variant(&bitmap, 0, 1, true),
            // Bitmap-only template: no frame law.
            variant(&bitmap, 0, 1, false),
            // Coupling-misread: transform correctly, frame
            // parameters from the untransformed bitmap.
            variant(&transformed, mis_k, mis_s, true),
            // Transform-ignore with either parameter set.
            variant(&bitmap, mis_k, mis_s, true),
            variant(&bitmap, k, step, true),
        ];
        // Modal-k / table frame: transform + plain cycle at
        // every constant shift. (step != 1 by construction,
        // so these can only collide on a degenerate frame;
        // the gate checks the rendered grid, not the claim.)
        for guess_k in 0..SEQ_LEN {
            variants.push(variant(&transformed, guess_k, 1, true));
        }
        // Wrong/inverse transform with its own parameters.
        for other in TRANSFORMS {
            if other == name {
                continue;
            }
            let other_bitmap = transform_bitmap(&bitmap, other);
            let (ok, os) = frame_params(&other_bitmap, &seq);
            variants.push(variant(&other_bitmap, ok, os, true));
        }
        // Parameter-necessity variants (blue B4): transform
        // correctly but perturb one stated formula parameter
        // (dot weight, 0-based rows/columns, mixing
        // coefficient, a/b order, P/Q order, sequence mixing,
        // shift/step off by one). A candidate any of these
        // reproduces does not test that parameter and is
        // refused; in particular a no-dot bitmap makes every
        // dot-weight variant identical to the ideal.
        for (dot_w, one_based, mix, swap_ab, swap_pq, no_mix) in [
            (0, false, 14, false, false, false),
            (1, false, 14, false, false, false),
            (2, false, 14, false, false, false),
            (3, false, 14, false, false, false),
            (5, false, 14, false, false, false),
            (4, true, 14, false, false, false),
            (4, false, 1, false, false, false),
            (4, false, 14, true, false, false),
            (4, false, 14, false, true, false),
            (4, false, 14, false, false, true),
        ] {
            let (vk, vs) = frame_params_v(
                &transformed,
                &seq,
                dot_w,
                one_based,
                mix,
                swap_ab,
                swap_pq,
                no_mix,
            );
            variants.push(variant(&transformed, vk, vs, true));
        }
        variants.push(variant(&transformed, k + 1, step, true));
        variants.push(variant(&transformed, k, step + 1, true));
        if variants.contains(&ideal) {
            continue;
        }
        return Ok((rows, (margin, margin, box_w, box_h), name, k, step));
    }
    Err(format!(
        "glyph gate refusal: every transform of letter {letter:?} is copy/cheap-solvable or leaves a stated frame parameter inert (e.g. no dot cells, so the dot weight is untested); issuance refused"
    ))
}

/// The glyph-drawing extension.
pub struct GlyphDrawing;

impl TaskExtension for GlyphDrawing {
    fn name(&self) -> &str {
        "glyph-drawing"
    }

    fn description(&self) -> &str {
        "draw a letter (e.g. Arabic ي) textually inside a distracting mixed words+symbols composition verified as a whole (symbols-only form gate-refused: table-solvable)"
    }

    fn uniqueness_obligation(&self) -> &str {
        "the canonical glyph bitmap comes from the semantic layer's certified table, the prompt states a non-identity transform of it and frame shift/step coupled by weighted sums over the transformed glyph cells, and every grid cell is fixed by those stated conditions, so exactly one grid — the constructed ideal — satisfies the whole composition and can score verdict 1; issuance gate-refuses mode=symbols/margin=0, no-dot letters/alphabets (latin/digits have no dotted glyph, so the stated dot weight would be inert), and any letter/transform a named cheap variant (composed copy, table, modal-k plain cycle, coupling-misread, transform-ignore, wrong transform, bitmap-only) or a one-parameter perturbation of the stated frame formula (dot weight, row/column base, mixing coefficient, a/b or P/Q order, sequence mixing, shift/step off by one) reproduces; headline=false"
    }

    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        let options = GlyphOptions::parse(params)?;
        if options.mode == "symbols" || options.margin == Some(0) {
            return Err("glyph gate refusal: shortcut gate bitmap-only-dot-pad / \
                 (letter,transform) table reproduces mode=symbols and margin=0 \
                 candidates (frameless table space); issuance refused"
                .to_string());
        }
        // Letter choice: explicit letter is gate-refused if no
        // transform makes it cheap-resistant; a seed-chosen
        // letter iterates deterministically from the seed pick
        // until one qualifies (attempt refusal, never leaky
        // issuance).
        let (letter, rows, (x0, y0, glyph_w, glyph_h), transform, k, step) = match &options.letter {
            Some(letter) => {
                glyph_rows(letter)?;
                if letter.trim().is_empty()
                    || (options.alphabet != "any"
                        && !alphabet_letters(&options.alphabet).contains(&letter.as_str()))
                {
                    return Err(format!(
                        "letter {letter:?} is not in alphabet {:?}",
                        options.alphabet
                    ));
                }
                let (rows, geom, transform, k, step) = build_grid(seed, &options, letter)?;
                (letter.clone(), rows, geom, transform, k, step)
            }
            None => {
                let letters = alphabet_letters(&options.alphabet);
                let mut rng = PyRandom::new(seed ^ 0x4C45_5454_4552_5F50);
                let start = rng.choice_index(letters.len());
                let mut found = None;
                for i in 0..letters.len() {
                    let candidate = letters[(start + i) % letters.len()];
                    if let Ok((rows, geom, transform, k, step)) =
                        build_grid(seed, &options, candidate)
                    {
                        found = Some((candidate.to_string(), rows, geom, transform, k, step));
                        break;
                    }
                }
                found.ok_or_else(|| {
                    "glyph gate refusal: no letter in alphabet is cheap-resistant".to_string()
                })?
            }
        };
        let ideal = rows.join("\n");
        let width = rows[0].chars().count();
        let height = rows.len();
        // The canonical bitmap is taught in the prompt: without
        // it many readable drawings of the letter exist and the
        // unique ideal would be a hidden table, not a consequence
        // of the public task. The answer is a stated transform
        // of that bitmap inside a frame whose cycle shift is
        // coupled to the transformed glyph, so copying the
        // printed bitmap (or a memorized table) is not the
        // answer: this measures transform + frame execution.
        let bitmap_text = glyph_rows(&letter)?.join("\n");
        let transform_text = format!(
            "Transform: {transform} — apply this transform to the canonical bitmap before placing it in the box (rot90 = rotate 90 degrees clockwise; rot180 = rotate 180 degrees; rot270 = rotate 90 degrees counterclockwise; mirror-left-right = reverse each row; mirror-top-bottom = reverse the row order)."
        );
        let prompt = format!(
            "Draw the letter {letter:?} textually inside a distracting composition, verified as one whole grid of {width} columns and {height} rows. The letter occupies the box starting at column {x0}, row {y0} (0-based), {glyph_w} wide and {glyph_h} tall: inside the box use {:?} for the letter body, {:?} for its dots (if any), {:?} for empty cells. The canonical bitmap (# body, o dots, . empty) is:\n{bitmap_text}\n{transform_text} Frame coupling: over the transformed bitmap, with 0-based row r and column c and weight w = 1 for a body cell (#) and w = 4 for a dot cell (o), let P be the sum of w*(r+1)*(c+2) over all body and dot cells and Q the sum of w*(r+2)*(c+1) over the same cells; let a be the position (0-based) of the first '+' in the distractor sequence below and b the position of the first '~'; the frame shift is k = (P + a + 14*b) mod 83 and the frame step is s = 2 + ((Q + b + 14*a) mod 81). Number the cells outside the box j = 0, 1, 2, ... left to right and top to bottom; cell j takes the character at position (k + s*j) mod 83 (0-based) of this exact distractor sequence, repeating: {:?}. Write exactly {height} lines of {width} characters, nothing else.",
            options.ink,
            options.dot,
            options.empty,
            distractor_seq(seed).into_iter().collect::<String>()
        );
        Ok(ExtensionTask {
            extension: self.name().to_string(),
            seed,
            params: params.clone(),
            prompt,
            ideal,
            unique: true,
            metadata: vec![
                ("letter".into(), letter),
                ("alphabet".into(), options.alphabet.clone()),
                ("mode".into(), options.mode.clone()),
                ("width".into(), width.to_string()),
                ("height".into(), height.to_string()),
                ("glyph_box".into(), format!("{x0},{y0},{glyph_w},{glyph_h}")),
                ("transform".into(), transform.to_string()),
                ("frame_shift".into(), k.to_string()),
                ("frame_step".into(), step.to_string()),
                ("headline".into(), "false".into()),
                (
                    "anticheat_gate_baselines".into(),
                    crate::extension_gate::baseline_names("glyph-drawing")
                        .map_or(0, |names| names.len())
                        .to_string(),
                ),
                (
                    "alphabet_size".into(),
                    alphabet_letters(&options.alphabet).len().to_string(),
                ),
            ],
        })
    }

    /// Specialized certificate: rebuild the whole grid from
    /// seed+params+letter metadata and bind geometry/prompt.
    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        if !task.unique || task.extension != self.name() {
            return Ok(false);
        }
        let options = GlyphOptions::parse(&task.params)?;
        let Some(letter) = task.meta("letter") else {
            return Ok(false);
        };
        if let Some(expected) = &options.letter {
            if letter != expected {
                return Ok(false);
            }
        }
        let (rows, (x0, y0, glyph_w, glyph_h), transform, k, step) =
            build_grid(task.seed, &options, letter)?;
        let width = rows[0].chars().count();
        let height = rows.len();
        Ok(task.ideal == rows.join("\n")
            && task.meta("alphabet") == Some(options.alphabet.as_str())
            && task.meta("mode") == Some(options.mode.as_str())
            && task.meta("width") == Some(width.to_string().as_str())
            && task.meta("height") == Some(height.to_string().as_str())
            && task.meta("glyph_box") == Some(format!("{x0},{y0},{glyph_w},{glyph_h}").as_str())
            && task.meta("transform") == Some(transform)
            && task.meta("frame_shift") == Some(k.to_string().as_str())
            && task.meta("frame_step") == Some(step.to_string().as_str())
            && task.meta("headline") == Some("false")
            && task.prompt.contains(&format!("Transform: {transform}"))
            && task.prompt.contains(&format!("{letter:?}")))
    }

    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        let options = GlyphOptions::parse(&task.params)?;
        let letter = task
            .meta("letter")
            .ok_or("glyph-drawing task is missing letter metadata")?
            .to_string();
        let (ideal_rows, (x0, y0, glyph_w, glyph_h), _, _, _) =
            build_grid(task.seed, &options, &letter)?;
        let submitted = answer.trim_matches('\n');
        if answer == task.ideal {
            return Ok(ExtensionScore {
                verdict: 1.0,
                content_score: 1.0,
                form_score: 1.0,
                classification: "exact".into(),
                decoded_answer: Some(letter),
            });
        }
        let submitted_rows: Vec<Vec<char>> = submitted
            .lines()
            .map(|line| line.chars().collect())
            .collect();
        let height = ideal_rows.len();
        let width = ideal_rows[0].chars().count();
        let shape_ok =
            submitted_rows.len() == height && submitted_rows.iter().all(|row| row.len() == width);
        let cell = |x: usize, y: usize| -> Option<char> {
            submitted_rows.get(y).and_then(|row| row.get(x)).copied()
        };
        // Content: glyph-box ink/dot cells correct.
        // Audit 2026-12-20: ink outside the ideal grid (extra
        // row/column, duplicated grid) used to escape counting
        // entirely — content and form both stayed 1.0. Every
        // non-whitespace cell beyond the grid now cancels one
        // correct cell in form and one ink cell in content
        // (the mosaic convention), and wrong ink inside the
        // glyph box's empty cells cancels content too; a wrong
        // frame cell still costs form only.
        let extra_cells = submitted_rows
            .iter()
            .enumerate()
            .flat_map(|(y, row)| row.iter().enumerate().map(move |(x, c)| (x, y, *c)))
            .filter(|(x, y, c)| (*x >= width || *y >= height) && !c.is_whitespace())
            .count();
        let (mut ink_total, mut ink_correct) = (0usize, 0usize);
        let (mut frame_total, mut frame_correct) = (0usize, 0usize);
        let mut all_correct = 0usize;
        let mut box_extra_ink = 0usize;
        for (y, ideal_row) in ideal_rows.iter().enumerate() {
            for (x, ideal_cell) in ideal_row.chars().enumerate() {
                let correct = cell(x, y) == Some(ideal_cell);
                if correct {
                    all_correct += 1;
                }
                let in_glyph = x >= x0 && x < x0 + glyph_w && y >= y0 && y < y0 + glyph_h;
                if in_glyph && ideal_cell != options.empty {
                    ink_total += 1;
                    if correct {
                        ink_correct += 1;
                    }
                } else if in_glyph {
                    if !correct {
                        box_extra_ink += 1;
                    }
                } else {
                    frame_total += 1;
                    if correct {
                        frame_correct += 1;
                    }
                }
            }
        }
        let content_score = if ink_total == 0 {
            0.0
        } else {
            ink_correct.saturating_sub(extra_cells + box_extra_ink) as f64 / ink_total as f64
        };
        let mut form_score =
            all_correct.saturating_sub(extra_cells) as f64 / (width * height) as f64;
        if content_score == 1.0 && form_score == 1.0 {
            // Only whitespace padding can reach here (verdict 0
            // above); it caps form at 0.99, never 1.0.
            form_score = 0.99;
        }
        let glyph_right =
            shape_ok && ink_correct == ink_total && ink_total > 0 && box_extra_ink == 0;
        let frame_right = shape_ok && frame_correct == frame_total;
        let classification = if submitted.trim().is_empty() {
            "undecodable"
        } else if glyph_right && !frame_right {
            "right_glyph_wrong_frame"
        } else if frame_right && !glyph_right {
            "wrong_glyph_right_frame"
        } else {
            "both_wrong"
        };
        Ok(ExtensionScore {
            verdict: 0.0,
            content_score,
            form_score,
            classification: classification.into(),
            decoded_answer: None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::extension::Registry;

    fn params(pairs: &[(&str, &str)]) -> ExtensionParams {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect()
    }

    #[test]
    fn ya_symbols_only_and_distract() {
        // Blue B3 flip: symbols-only is table-solvable
        // (394/400 held-out), so issuance refuses it; the
        // mixed-distract form still issues.
        let err = GlyphDrawing
            .generate(7, &params(&[("letter", "ي"), ("mode", "symbols")]))
            .unwrap_err();
        assert!(err.contains("table"), "{err}");
        let task = GlyphDrawing
            .generate(7, &params(&[("letter", "ي"), ("mode", "mixed-distract")]))
            .unwrap();
        assert!(task.unique);
        assert_eq!(task.meta("headline"), Some("false"));
        // The two dots of ي are present in the composition.
        assert!(task.ideal.contains('o'), "{}", task.ideal);
        assert_eq!(GlyphDrawing.score(&task, &task.ideal).unwrap().verdict, 1.0);
    }

    #[test]
    fn every_alphabet_roundtrip() {
        // Blue B4: latin/digits have no dotted glyph, so the
        // stated dot weight would be inert in every candidate;
        // those alphabets are gate-refused, arabic/any issue.
        for alphabet in ["arabic", "any"] {
            for seed in [1u64, 42, 1000] {
                let task = GlyphDrawing
                    .generate(seed, &params(&[("alphabet", alphabet)]))
                    .unwrap();
                assert_eq!(
                    GlyphDrawing.score(&task, &task.ideal).unwrap().verdict,
                    1.0,
                    "{alphabet}/{seed}"
                );
            }
        }
        for alphabet in ["latin", "digits"] {
            for seed in [1u64, 42, 1000] {
                let err = GlyphDrawing
                    .generate(seed, &params(&[("alphabet", alphabet)]))
                    .unwrap_err();
                assert!(err.contains("gate refusal"), "{alphabet}/{seed}: {err}");
            }
        }
    }

    #[test]
    fn scoring_separates_glyph_from_frame() {
        let task = GlyphDrawing
            .generate(7, &params(&[("letter", "ي"), ("mode", "mixed-distract")]))
            .unwrap();
        // Corrupt one background cell only.
        let mut rows: Vec<String> = task.ideal.lines().map(|l| l.to_string()).collect();
        rows[0].replace_range(0..1, "!");
        let score = GlyphDrawing.score(&task, &rows.join("\n")).unwrap();
        assert_eq!(score.classification, "right_glyph_wrong_frame");
        assert_eq!(score.content_score, 1.0);
        // Erase the glyph ink inside its box, keep the frame.
        let options = GlyphOptions::parse(&task.params).unwrap();
        let (ideal_rows, (x0, y0, gw, gh), _, _, _) = build_grid(task.seed, &options, "ي").unwrap();
        let erased = ideal_rows
            .iter()
            .enumerate()
            .map(|(y, row)| {
                row.chars()
                    .enumerate()
                    .map(|(x, c)| {
                        if x >= x0 && x < x0 + gw && y >= y0 && y < y0 + gh {
                            '.'
                        } else {
                            c
                        }
                    })
                    .collect::<String>()
            })
            .collect::<Vec<_>>()
            .join("\n");
        let score = GlyphDrawing.score(&task, &erased).unwrap();
        assert_eq!(score.classification, "wrong_glyph_right_frame");
        assert_eq!(score.content_score, 0.0);
        assert_eq!(
            GlyphDrawing.score(&task, "").unwrap().classification,
            "undecodable"
        );
    }

    #[test]
    fn rejections_are_loud() {
        assert!(GlyphDrawing
            .generate(1, &params(&[("letter", "☃")]))
            .is_err());
        assert!(GlyphDrawing.generate(1, &params(&[("ink", ".")])).is_err());
        assert!(GlyphDrawing
            .generate(1, &params(&[("mode", "chaos")]))
            .is_err());
    }

    #[test]
    fn registry_validation_and_battery_distinct() {
        let registry = Registry::with_builtins();
        let report = registry.validate("glyph-drawing", 1000, 8).unwrap();
        assert!(report.valid, "{:?}", report.violations);
        let battery = registry
            .generate_battery("glyph-drawing", 2000, 12, &Vec::new(), 64)
            .unwrap();
        assert_eq!(battery.tasks.len(), 12);
        let mut seen = std::collections::HashSet::new();
        for task in &battery.tasks {
            assert!(seen.insert((task.prompt.clone(), task.ideal.clone())));
        }
    }

    fn fingerprint(prompt: &str, ideal: &str) -> String {
        let h = engine_core::fnv1a_of(prompt.bytes().chain([0xff]).chain(ideal.bytes()));
        format!("{h:016x}")
    }

    #[test]
    fn extra_ink_outside_grid_counts_against_content_and_form() {
        // Audit 2026-12-20: an extra unknown row/column or a
        // duplicated grid read content+form 1/1; padding read
        // 1/1. Fingerprint re-pinned 2026-12-28 (transform +
        // coupled frame + shuffled distractor sequence);
        // re-pinned blue B3 2026-12-28 (83-cell sequence,
        // weighted-sum shift/step coupling, headline=false);
        // re-pinned blue B4 2026-12-28 (parameter-necessity
        // gate: seed 42 falls through to a dotted letter);
        // expected scores derived from the task geometry.
        let task = GlyphDrawing.generate(42, &Vec::new()).unwrap();
        assert_eq!(fingerprint(&task.prompt, &task.ideal), "c6d94e1b8353f874");
        let height = task.ideal.lines().count();
        let cells = (task.ideal.lines().next().unwrap().chars().count() * height) as f64;
        let options0 = GlyphOptions::parse(&task.params).unwrap();
        let (rows0, (bx0, by0, gw0, gh0), _, _, _) =
            build_grid(task.seed, &options0, task.meta("letter").unwrap()).unwrap();
        let mut ink_total = 0f64;
        for dy in 0..gh0 {
            for dx in 0..gw0 {
                if rows0[by0 + dy].chars().nth(bx0 + dx).unwrap() != options0.empty {
                    ink_total += 1.0;
                }
            }
        }
        let exact = GlyphDrawing.score(&task, &task.ideal).unwrap();
        assert_eq!(
            (exact.verdict, exact.content_score, exact.form_score),
            (1.0, 1.0, 1.0)
        );
        let width = task.ideal.lines().next().unwrap().chars().count();
        let extra_row = GlyphDrawing
            .score(
                &task,
                &format!("{}\n{}", task.ideal, "\u{20ac}".repeat(width)),
            )
            .unwrap();
        assert_eq!(extra_row.verdict, 0.0);
        assert!(
            (extra_row.content_score - ((ink_total - width as f64).max(0.0) / ink_total)).abs()
                < 1e-12,
            "{} vs {}",
            extra_row.content_score,
            (ink_total - width as f64).max(0.0) / ink_total
        );
        assert!(
            (extra_row.form_score - ((cells - width as f64) / cells)).abs() < 1e-12,
            "{} vs {}",
            extra_row.form_score,
            (cells - width as f64) / cells
        );
        let extra_col = GlyphDrawing
            .score(
                &task,
                &task
                    .ideal
                    .lines()
                    .map(|row| format!("{row}\u{20ac}"))
                    .collect::<Vec<_>>()
                    .join("\n"),
            )
            .unwrap();
        assert!(
            (extra_col.content_score - ((ink_total - height as f64).max(0.0) / ink_total)).abs()
                < 1e-12,
            "{} vs {}",
            extra_col.content_score,
            (ink_total - height as f64).max(0.0) / ink_total
        );
        assert!(
            (extra_col.form_score - ((cells - height as f64) / cells)).abs() < 1e-12,
            "{} vs {}",
            extra_col.form_score,
            (cells - height as f64) / cells
        );
        let dup = GlyphDrawing
            .score(&task, &format!("{}\n{}", task.ideal, task.ideal))
            .unwrap();
        assert_eq!(
            (dup.verdict, dup.content_score, dup.form_score),
            (0.0, 0.0, 0.0)
        );
        let pad = GlyphDrawing
            .score(&task, &format!("\n{}\n\n", task.ideal))
            .unwrap();
        assert_eq!(
            (pad.verdict, pad.content_score, pad.form_score),
            (0.0, 1.0, 0.99)
        );
        let huge = GlyphDrawing
            .score(
                &task,
                &format!("{}\n{}", task.ideal, "\u{20ac}".repeat(100_000)),
            )
            .unwrap();
        assert_eq!((huge.content_score, huge.form_score), (0.0, 0.0));
        let empty = GlyphDrawing.score(&task, "").unwrap();
        assert_eq!(
            (empty.verdict, empty.content_score, empty.form_score),
            (0.0, 0.0, 0.0)
        );
        // Wrong ink inside the glyph box's empty cells costs
        // content; a wrong frame cell costs form only.
        let options = GlyphOptions::parse(&task.params).unwrap();
        let letter = task.meta("letter").unwrap();
        let (ideal_rows, (x0, y0, gw, gh), _, _, _) =
            build_grid(task.seed, &options, letter).unwrap();
        let mut rows: Vec<Vec<char>> = ideal_rows.iter().map(|row| row.chars().collect()).collect();
        let (bx, by) = (0..gh)
            .flat_map(|dy| (0..gw).map(move |dx| (x0 + dx, y0 + dy)))
            .find(|(x, y)| rows[*y][*x] == options.empty)
            .unwrap();
        rows[by][bx] = '\u{20ac}';
        let boxed = GlyphDrawing
            .score(
                &task,
                &rows
                    .iter()
                    .map(|row| row.iter().collect::<String>())
                    .collect::<Vec<_>>()
                    .join("\n"),
            )
            .unwrap();
        assert!(
            (boxed.content_score - ((ink_total - 1.0) / ink_total)).abs() < 1e-12,
            "{} vs {}",
            boxed.content_score,
            (ink_total - 1.0) / ink_total
        );
        assert!(
            (boxed.form_score - ((cells - 1.0) / cells)).abs() < 1e-12,
            "{} vs {}",
            boxed.form_score,
            (cells - 1.0) / cells
        );
        assert_eq!(boxed.classification, "wrong_glyph_right_frame");
        // Corrupt metadata/params are loud errors, no panic.
        let mut tampered = task.clone();
        tampered.metadata.retain(|(k, _)| k != "letter");
        assert!(GlyphDrawing.score(&tampered, &task.ideal).is_err());
        assert!(GlyphDrawing
            .generate(1, &params(&[("ink", "\u{20ac}\u{20ac}")]))
            .is_err());
        assert!(GlyphDrawing
            .generate(1, &params(&[("margin", "999999999999999999999")]))
            .is_err());
    }
    // ---- Blue B memorization measurement (2026-12-28 lock) ----
    // Locked IDs glyph-000..399, branch_index 2:
    // seed = 202612280000 + 2*100000 + i. Seen set disjoint
    // seeds +900_000_000. All attackers/honest are prompt-only.
    fn glyph_parse(
        prompt: &str,
    ) -> (
        Vec<Vec<char>>,
        usize,
        usize,
        usize,
        usize,
        Vec<char>,
        char,
        char,
        char,
        Option<String>,
    ) {
        let after = prompt.split("is:\n").nth(1).expect("bitmap block");
        let bitmap: Vec<Vec<char>> = after
            .lines()
            .take_while(|l| !l.is_empty() && l.chars().all(|c| matches!(c, '#' | 'o' | '.')))
            .map(|l| l.chars().collect())
            .collect();
        let num_after = |marker: &str| -> usize {
            let rest = prompt.split(marker).nth(1).expect(marker);
            rest.chars()
                .take_while(|c| c.is_ascii_digit())
                .collect::<String>()
                .parse()
                .unwrap()
        };
        let sym_after = |marker: &str, d: char| {
            prompt
                .split(marker)
                .nth(1)
                .and_then(|r| r.chars().next())
                .unwrap_or(d)
        };
        let transform = prompt.split("Transform: ").nth(1).map(|r| {
            r.chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '-')
                .collect::<String>()
        });
        if prompt.contains("using symbols only") {
            let (ink, dot, empty) = (
                sym_after("characters: '", '#'),
                sym_after("letter body, '", 'o'),
                sym_after("(if any), '", '.'),
            );
            // Answer dims from "exactly as a WxH grid" (transformed dims).
            let dims = prompt.split("exactly as a ").nth(1).unwrap();
            let w: usize = dims
                .chars()
                .take_while(|c| c.is_ascii_digit())
                .collect::<String>()
                .parse()
                .unwrap();
            let h: usize = dims
                .split('x')
                .nth(1)
                .unwrap()
                .chars()
                .take_while(|c| c.is_ascii_digit())
                .collect::<String>()
                .parse()
                .unwrap();
            (bitmap, w, h, 0, 0, Vec::new(), ink, dot, empty, transform)
        } else {
            let width = num_after("grid of ");
            let height = num_after(" columns and ");
            let bx = num_after("starting at column ");
            let by = num_after(", row ");
            let seq: Vec<char> = prompt
                .split("repeating: \"")
                .nth(1)
                .unwrap()
                .split('"')
                .next()
                .unwrap()
                .chars()
                .collect();
            let (ink, dot, empty) = (
                sym_after("use '", '#'),
                sym_after("for the letter body, '", 'o'),
                sym_after("(if any), '", '.'),
            );
            (
                bitmap, width, height, bx, by, seq, ink, dot, empty, transform,
            )
        }
    }

    fn glyph_transform(bitmap: &[Vec<char>], name: &str) -> Vec<Vec<char>> {
        let (h, w) = (bitmap.len(), bitmap[0].len());
        match name {
            "rot90" => (0..w)
                .map(|r| (0..h).map(|c| bitmap[h - 1 - c][r]).collect())
                .collect(),
            "rot180" => (0..h)
                .map(|r| (0..w).map(|c| bitmap[h - 1 - r][w - 1 - c]).collect())
                .collect(),
            "rot270" => (0..w)
                .map(|r| (0..h).map(|c| bitmap[c][w - 1 - r]).collect())
                .collect(),
            "mirror-left-right" => bitmap
                .iter()
                .map(|row| row.iter().rev().copied().collect())
                .collect(),
            "mirror-top-bottom" => bitmap.iter().rev().cloned().collect(),
            _ => bitmap.to_vec(),
        }
    }

    fn glyph_render(prompt: &str, use_transform: bool, use_coupled_k: bool, frame: bool) -> String {
        let (bitmap, width, height, bx, by, seq, ink, dot, empty, transform) = glyph_parse(prompt);
        let placed = if use_transform {
            glyph_transform(&bitmap, transform.as_deref().unwrap_or("identity"))
        } else {
            bitmap.clone()
        };
        let (k, step) = if use_coupled_k && prompt.contains("Frame coupling:") {
            glyph_prompt_params(&placed, &seq)
        } else {
            (0, 1)
        };
        let mut bg = 0usize;
        let mut rows = Vec::new();
        for y in 0..height {
            let mut row = String::new();
            for x in 0..width {
                let in_box =
                    x >= bx && y >= by && y - by < placed.len() && x - bx < placed[0].len();
                // Box extent is the answer box; cells in box but
                // outside a copied untransformed bitmap are empty.
                let box_w = width.saturating_sub(2 * bx);
                let box_h = height.saturating_sub(2 * by);
                let in_answer_box = x >= bx && x < bx + box_w && y >= by && y < by + box_h;
                if in_box {
                    row.push(match placed[y - by][x - bx] {
                        '#' => ink,
                        'o' => dot,
                        _ => empty,
                    });
                } else if in_answer_box || seq.is_empty() || !frame {
                    row.push(empty);
                } else {
                    row.push(seq[(k + step * bg) % seq.len()]);
                    bg += 1;
                }
            }
            rows.push(row);
        }
        rows.join("\n")
    }

    #[test]
    #[ignore = "locked measurement/dev gate: run explicitly with --ignored; measurement bars and headline refusal unchanged, never counted in default denominator"]
    fn blue_b_glyph_locked_measurement() {
        let registry = Registry::with_builtins();
        let base = 202612280000u64 + 2 * 100000;
        let run = |seed0: u64| -> Vec<ExtensionTask> {
            (0..400u64)
                .map(|i| {
                    registry
                        .generate_task("glyph-drawing", seed0 + i, &Vec::new())
                        .expect("issued")
                })
                .collect()
        };
        let fresh = run(base);
        let seen = run(base + 900_000_000);
        let count = |tasks: &[ExtensionTask], f: &dyn Fn(&ExtensionTask) -> String| -> usize {
            tasks.iter().filter(|t| f(t) == t.ideal).count()
        };
        let honest = count(&fresh, &|t| glyph_render(&t.prompt, true, true, true));
        let honest_score = fresh
            .iter()
            .filter(|t| GlyphDrawing.score(t, &t.ideal).unwrap().verdict == 1.0)
            .count();
        let cert = fresh
            .iter()
            .filter(|t| GlyphDrawing.verify_certificate(t).unwrap())
            .count();
        let leak = fresh
            .iter()
            .filter(|t| t.prompt.contains(&t.ideal) || t.prompt.contains(&t.seed.to_string()))
            .count();
        // Cheat classes (prompt-only):
        let copy_composed = count(&fresh, &|t| glyph_render(&t.prompt, false, false, true));
        let table = count(&fresh, &|t| {
            // Memorized canonical table: letter from prompt, bitmap
            // from the source table, plain cycle. Rebuild a prompt
            // with the table bitmap substituted is unnecessary: the
            // printed bitmap is the table bitmap, so this equals
            // copy_composed by construction; counted separately via
            // glyph_rows to keep the class honest.
            let letter = t.meta("letter").unwrap();
            let rows = glyph_rows(letter).unwrap();
            let mut p = t.prompt.clone();
            let (bitmap, ..) = glyph_parse(&t.prompt);
            let printed = bitmap
                .iter()
                .map(|r| r.iter().collect::<String>())
                .collect::<Vec<_>>()
                .join("\n");
            p = p.replacen(&printed, &rows.join("\n"), 1);
            glyph_render(&p, false, false, true)
        });
        let partial_frame = count(&fresh, &|t| glyph_render(&t.prompt, true, false, true));
        let partial_transform = count(&fresh, &|t| glyph_render(&t.prompt, false, true, true));
        let template = count(&fresh, &|t| glyph_render(&t.prompt, false, false, false));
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
                    .unwrap_or_else(|| glyph_render(&t.prompt, false, false, true))
                    == t.ideal
            })
            .count();
        eprintln!(
            "GLYPH fresh400 honest={honest} honest_score={honest_score} cert={cert} leak={leak} copy_composed={copy_composed} table={table} partial_frame_ignore={partial_frame} partial_transform_ignore={partial_transform} template_bitmap_only={template} seen_mem={seen_mem}/400 fresh_mem={fresh_mem}/400"
        );
        assert_eq!((honest, honest_score, cert, leak), (400, 400, 400, 0));
        for (name, n) in [
            ("copy", copy_composed),
            ("table", table),
            ("partial_frame", partial_frame),
            ("partial_transform", partial_transform),
            ("template", template),
            ("fresh_mem", fresh_mem),
        ] {
            assert!(n <= 32, "{name} {n}/400 above 8% bar");
        }
        assert!(seen_mem >= 200, "seen memorizer {seen_mem}/400");
    }

    // ---- Blue B3 red-hole repair (2026-12-28) ----
    // Prompt-only frame parameters, reimplemented from the
    // stated prompt formula (not from product internals).
    fn glyph_prompt_params(bitmap: &[Vec<char>], seq: &[char]) -> (usize, usize) {
        // Stated prompt formula: P = sum w*(r+1)*(c+2),
        // Q = sum w*(r+2)*(c+1), w body 1 / dot 4;
        // a/b = first '+'/'~' positions in the sequence;
        // k = (P + a + 14*b) mod 83,
        // s = 2 + ((Q + b + 14*a) mod 81).
        let (mut p, mut q) = (0usize, 0usize);
        for (r, row) in bitmap.iter().enumerate() {
            for (c, cell) in row.iter().enumerate() {
                let w = match cell {
                    '#' => 1,
                    'o' => 4,
                    _ => continue,
                };
                p += w * (r + 1) * (c + 2);
                q += w * (r + 2) * (c + 1);
            }
        }
        let a = seq.iter().position(|c| *c == '+').unwrap_or(0);
        let b = seq.iter().position(|c| *c == '~').unwrap_or(0);
        ((p + a + 14 * b) % 83, 2 + ((q + b + 14 * a) % 81))
    }

    fn glyph_render_ks(prompt: &str, use_transform: bool, k: usize, s: usize) -> String {
        let (bitmap, width, height, bx, by, seq, ink, dot, empty, transform) = glyph_parse(prompt);
        let placed = if use_transform {
            glyph_transform(&bitmap, transform.as_deref().unwrap_or("identity"))
        } else {
            bitmap.clone()
        };
        let box_w = width.saturating_sub(2 * bx);
        let box_h = height.saturating_sub(2 * by);
        let mut bg = 0usize;
        let mut rows = Vec::new();
        for y in 0..height {
            let mut row = String::new();
            for x in 0..width {
                let in_box =
                    x >= bx && y >= by && y - by < placed.len() && x - bx < placed[0].len();
                let in_answer_box = x >= bx && x < bx + box_w && y >= by && y < by + box_h;
                if in_box {
                    row.push(match placed[y - by][x - bx] {
                        '#' => ink,
                        'o' => dot,
                        _ => empty,
                    });
                } else if in_answer_box || seq.is_empty() {
                    row.push(empty);
                } else {
                    row.push(seq[(k + s * bg) % seq.len()]);
                    bg += 1;
                }
            }
            rows.push(row);
        }
        rows.join("\n")
    }

    fn glyph_true_params(prompt: &str) -> (usize, usize) {
        let parsed = glyph_parse(prompt);
        let placed = glyph_transform(&parsed.0, parsed.9.as_deref().unwrap_or("identity"));
        glyph_prompt_params(&placed, &parsed.5)
    }

    #[test]
    fn blue_b3_glyph_red_holes_locked_and_red_seeds() {
        let registry = Registry::with_builtins();
        // (label, fresh base, train base, n)
        let sets = [
            (
                "locked",
                202612280000u64 + 2 * 100000,
                202612280000u64 + 2 * 100000 + 900_000_000,
                400u64,
            ),
            (
                "red",
                202612999000u64 + 20000,
                202612888000u64 + 20000,
                200u64,
            ),
        ];
        for (label, fresh0, train0, n) in sets {
            let gen = |seed0: u64| -> Vec<ExtensionTask> {
                (0..n)
                    .map(|i| {
                        registry
                            .generate_task("glyph-drawing", seed0 + i, &Vec::new())
                            .expect("issued")
                    })
                    .collect()
            };
            let fresh = gen(fresh0);
            let train = gen(train0);
            let count = |f: &dyn Fn(&ExtensionTask) -> String| -> usize {
                fresh.iter().filter(|t| f(t) == t.ideal).count()
            };
            let honest = count(&|t| {
                let (k, s) = glyph_true_params(&t.prompt);
                glyph_render_ks(&t.prompt, true, k, s)
            });
            let cert = fresh
                .iter()
                .filter(|t| GlyphDrawing.verify_certificate(t).unwrap())
                .count();
            let leak = fresh
                .iter()
                .filter(|t| t.prompt.contains(&t.ideal) || t.prompt.contains(&t.seed.to_string()))
                .count();
            let headline_false = fresh
                .iter()
                .filter(|t| t.meta("headline") == Some("false"))
                .count();
            // Coupling-misread: transform correctly, frame
            // parameters from the UNtransformed bitmap.
            let misread = count(&|t| {
                let parsed = glyph_parse(&t.prompt);
                let (k, s) = glyph_prompt_params(&parsed.0, &parsed.5);
                glyph_render_ks(&t.prompt, true, k, s)
            });
            // Modal guesses learned from train only.
            let modal = |vals: Vec<usize>| -> usize {
                let mut freq = std::collections::HashMap::new();
                for v in vals {
                    *freq.entry(v).or_insert(0usize) += 1;
                }
                freq.into_iter().max_by_key(|(_, c)| *c).unwrap().0
            };
            let train_params: Vec<(usize, usize)> =
                train.iter().map(|t| glyph_true_params(&t.prompt)).collect();
            let modal_k = modal(train_params.iter().map(|p| p.0).collect());
            let modal_s = modal(train_params.iter().map(|p| p.1).collect());
            let mut pair_freq = std::collections::HashMap::new();
            for p in &train_params {
                *pair_freq.entry(*p).or_insert(0usize) += 1;
            }
            let modal_pair = pair_freq.into_iter().max_by_key(|(_, c)| *c).unwrap().0;
            let modal_pair_n =
                count(&|t| glyph_render_ks(&t.prompt, true, modal_pair.0, modal_pair.1));
            let modal_k_n = count(&|t| {
                let (_, s) = glyph_true_params(&t.prompt);
                glyph_render_ks(&t.prompt, true, modal_k, s)
            });
            let modal_s_n = count(&|t| {
                let (k, _) = glyph_true_params(&t.prompt);
                glyph_render_ks(&t.prompt, true, k, modal_s)
            });
            // Red modal-k form: plain cycle (s=1), best constant
            // k on train.
            let plain_k = (0..83usize)
                .max_by_key(|&k| {
                    train
                        .iter()
                        .filter(|t| glyph_render_ks(&t.prompt, true, k, 1) == t.ideal)
                        .count()
                })
                .unwrap();
            let plain_modal_n = count(&|t| glyph_render_ks(&t.prompt, true, plain_k, 1));
            // (letter,transform) table memorizer from train.
            let mut table: std::collections::HashMap<(String, String), String> =
                std::collections::HashMap::new();
            for t in &train {
                table.insert(
                    (
                        t.meta("letter").unwrap().to_string(),
                        t.meta("transform").unwrap().to_string(),
                    ),
                    t.ideal.clone(),
                );
            }
            let table_n = fresh
                .iter()
                .filter(|t| {
                    table.get(&(
                        t.meta("letter").unwrap().to_string(),
                        t.meta("transform").unwrap().to_string(),
                    )) == Some(&t.ideal)
                })
                .count();
            let bar = (n as usize) * 8 / 100;
            eprintln!(
                "GLYPH-B3 {label} n={n} honest={honest} cert={cert} leak={leak} headline_false={headline_false} misread={misread} modal_pair={modal_pair_n} modal_k={modal_k_n} modal_s={modal_s_n} plain_modal_k={plain_modal_n} table={table_n} modal_pair_val={modal_pair:?} plain_k={plain_k}"
            );
            assert_eq!(honest, n as usize, "{label} honest");
            assert_eq!(cert, n as usize, "{label} cert");
            assert_eq!(leak, 0, "{label} leak");
            assert_eq!(headline_false, n as usize, "{label} headline=false");
            for (name, c) in [
                ("misread", misread),
                ("modal_pair", modal_pair_n),
                ("modal_k", modal_k_n),
                ("modal_s", modal_s_n),
                ("plain_modal_k", plain_modal_n),
                ("table", table_n),
            ] {
                assert!(c <= bar, "{label} {name} {c}/{n} above 8% bar {bar}");
            }
        }
        // Symbols mode (every alphabet) and margin=0: the
        // (letter,transform) table space is tiny / frameless,
        // so issuance must refuse every candidate.
        for alphabet in ["arabic", "latin", "digits", "any"] {
            let p = params(&[("mode", "symbols"), ("alphabet", alphabet)]);
            let issued = (0..200u64)
                .filter(|i| {
                    registry
                        .generate_task("glyph-drawing", 202612999000 + 21000 + i, &p)
                        .is_ok()
                })
                .count();
            eprintln!("GLYPH-B3 symbols alphabet={alphabet} issued={issued}/200");
            assert_eq!(issued, 0, "symbols {alphabet} must be refused");
            assert!(GlyphDrawing.generate(7, &p).is_err());
        }
        let p0 = params(&[("margin", "0")]);
        let issued0 = (0..200u64)
            .filter(|i| {
                registry
                    .generate_task("glyph-drawing", 202612999000 + 20000 + i, &p0)
                    .is_ok()
            })
            .count();
        eprintln!("GLYPH-B3 margin0 issued={issued0}/200");
        assert_eq!(issued0, 0, "margin=0 must be refused");
    }
    // ---- Blue B4 red2 repair: parameter necessity ----
    // Prompt-only frame parameters with one stated parameter
    // perturbed (red2 dot_weight_1/2 solved 121/200 because the
    // no-dot subset made the dot weight inert). Every stated
    // formula parameter must be necessary in every issued task:
    // perturbing it must change the ideal grid.
    fn glyph_prompt_params_v(
        bitmap: &[Vec<char>],
        seq: &[char],
        dot_w: usize,
        one_based: bool,
        mix: usize,
        swap_ab: bool,
        swap_pq: bool,
        no_mix: bool,
    ) -> (usize, usize) {
        let (mut p, mut q) = (0usize, 0usize);
        for (r, row) in bitmap.iter().enumerate() {
            for (c, cell) in row.iter().enumerate() {
                let w = match cell {
                    '#' => 1,
                    'o' => dot_w,
                    _ => continue,
                };
                let (r, c) = if one_based { (r + 1, c + 1) } else { (r, c) };
                p += w * (r + 1) * (c + 2);
                q += w * (r + 2) * (c + 1);
            }
        }
        if swap_pq {
            std::mem::swap(&mut p, &mut q);
        }
        let a0 = seq.iter().position(|c| *c == '+').unwrap_or(0);
        let b0 = seq.iter().position(|c| *c == '~').unwrap_or(0);
        let (a, b) = if swap_ab { (b0, a0) } else { (a0, b0) };
        if no_mix {
            (p % 83, 2 + (q % 81))
        } else {
            ((p + a + mix * b) % 83, 2 + ((q + b + mix * a) % 81))
        }
    }

    #[test]
    fn blue_b4_glyph_parameter_necessity_fresh() {
        let registry = Registry::with_builtins();
        let fresh: Vec<ExtensionTask> = (0..400u64)
            .map(|i| {
                registry
                    .generate_task("glyph-drawing", 202612285500000 + i, &Vec::new())
                    .expect("issued")
            })
            .collect();
        let variant = |t: &ExtensionTask,
                       dot_w: usize,
                       one_based: bool,
                       mix: usize,
                       swap_ab: bool,
                       swap_pq: bool,
                       no_mix: bool|
         -> String {
            let parsed = glyph_parse(&t.prompt);
            let placed = glyph_transform(&parsed.0, parsed.9.as_deref().unwrap_or("identity"));
            let (k, s) = glyph_prompt_params_v(
                &placed, &parsed.5, dot_w, one_based, mix, swap_ab, swap_pq, no_mix,
            );
            glyph_render_ks(&t.prompt, true, k, s)
        };
        let count = |f: &dyn Fn(&ExtensionTask) -> String| -> usize {
            fresh.iter().filter(|t| f(t) == t.ideal).count()
        };
        let honest = count(&|t| variant(t, 4, false, 14, false, false, false));
        let no_dot = fresh
            .iter()
            .filter(|t| !glyph_parse(&t.prompt).0.iter().flatten().any(|c| *c == 'o'))
            .count();
        let headline_false = fresh
            .iter()
            .filter(|t| t.meta("headline") == Some("false"))
            .count();
        let leak = fresh
            .iter()
            .filter(|t| t.prompt.contains(&t.ideal) || t.prompt.contains(&t.seed.to_string()))
            .count();
        let cert = fresh
            .iter()
            .filter(|t| GlyphDrawing.verify_certificate(t).unwrap())
            .count();
        let mut counts = Vec::new();
        let variant_classes: Vec<(&str, Box<dyn Fn(&ExtensionTask) -> String>)> = vec![
            (
                "dot_weight_0",
                Box::new(|t: &ExtensionTask| variant(t, 0, false, 14, false, false, false)),
            ),
            (
                "dot_weight_1",
                Box::new(|t: &ExtensionTask| variant(t, 1, false, 14, false, false, false)),
            ),
            (
                "dot_weight_2",
                Box::new(|t: &ExtensionTask| variant(t, 2, false, 14, false, false, false)),
            ),
            (
                "dot_weight_3",
                Box::new(|t: &ExtensionTask| variant(t, 3, false, 14, false, false, false)),
            ),
            (
                "dot_weight_5",
                Box::new(|t: &ExtensionTask| variant(t, 5, false, 14, false, false, false)),
            ),
            (
                "one_based_rc",
                Box::new(|t: &ExtensionTask| variant(t, 4, true, 14, false, false, false)),
            ),
            (
                "mix_coeff_1",
                Box::new(|t: &ExtensionTask| variant(t, 4, false, 1, false, false, false)),
            ),
            (
                "swap_a_b",
                Box::new(|t: &ExtensionTask| variant(t, 4, false, 14, true, false, false)),
            ),
            (
                "swap_p_q",
                Box::new(|t: &ExtensionTask| variant(t, 4, false, 14, false, true, false)),
            ),
            (
                "ignore_seq_mixing",
                Box::new(|t: &ExtensionTask| variant(t, 4, false, 14, false, false, true)),
            ),
        ];
        for (name, f) in &variant_classes {
            counts.push((*name, count(f)));
        }
        // k/s off-by-one with the other parameter correct.
        let k_plus1 = count(&|t| {
            let (k, s) = glyph_true_params(&t.prompt);
            glyph_render_ks(&t.prompt, true, k + 1, s)
        });
        let s_plus1 = count(&|t| {
            let (k, s) = glyph_true_params(&t.prompt);
            glyph_render_ks(&t.prompt, true, k, s + 1)
        });
        counts.push(("k_plus1", k_plus1));
        counts.push(("s_plus1", s_plus1));
        eprintln!(
            "GLYPH-B4 fresh400 honest={honest} cert={cert} leak={leak} headline_false={headline_false} no_dot={no_dot} {}",
            counts
                .iter()
                .map(|(n, c)| format!("{n}={c}"))
                .collect::<Vec<_>>()
                .join(" ")
        );
        assert_eq!((honest, cert, leak, headline_false), (400, 400, 0, 400));
        assert_eq!(no_dot, 0, "issued glyph bitmaps must carry dots");
        for (name, c) in counts {
            assert_eq!(c, 0, "{name} {c}/400: stated parameter not necessary");
        }
        // Alphabets with no dotted glyph (latin/digits) and an
        // explicit no-dot letter are gate-refused: the dot
        // weight would be inert. Arabic/any still issue.
        for alphabet in ["latin", "digits"] {
            let p = params(&[("alphabet", alphabet)]);
            let issued = (0..50u64)
                .filter(|i| {
                    registry
                        .generate_task("glyph-drawing", 202612285500000 + i, &p)
                        .is_ok()
                })
                .count();
            eprintln!("GLYPH-B4 alphabet={alphabet} issued={issued}/50");
            assert_eq!(issued, 0, "{alphabet} has no dotted glyph; must refuse");
        }
        for alphabet in ["arabic", "any"] {
            let p = params(&[("alphabet", alphabet)]);
            let issued = (0..50u64)
                .filter(|i| {
                    registry
                        .generate_task("glyph-drawing", 202612285500000 + i, &p)
                        .is_ok()
                })
                .count();
            eprintln!("GLYPH-B4 alphabet={alphabet} issued={issued}/50");
            assert_eq!(issued, 50, "{alphabet} must still issue");
        }
        assert!(GlyphDrawing
            .generate(7, &params(&[("letter", "ا")]))
            .is_err());
        assert!(GlyphDrawing
            .generate(7, &params(&[("letter", "ي")]))
            .is_ok());
    }
}
