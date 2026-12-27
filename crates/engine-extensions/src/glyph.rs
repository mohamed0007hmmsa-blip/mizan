//! Glyph-drawing tasks (Mohamed, 2026-12-18): draw a letter
//! (e.g. Arabic ي) textually, with symbols only, or embedded in
//! a mixed words+symbols+shapes composition designed to
//! distract the model — verified as one whole composition.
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

/// Letters available under an alphabet choice.
fn alphabet_letters(alphabet: &str) -> Vec<&'static str> {
    match alphabet {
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
    }
}

/// Glyph box geometry: (x0, y0, width, height).
type GlyphBox = (usize, usize, usize, usize);

/// Build the ideal grid and its geometry.
fn build_grid(
    seed: u64,
    options: &GlyphOptions,
    letter: &str,
) -> Result<(Vec<String>, GlyphBox), String> {
    let bitmap = glyph_rows(letter)?;
    let glyph_h = bitmap.len();
    let glyph_w = bitmap[0].chars().count();
    // Seed-derived margin (1..=3) when not specified: fresh
    // composition geometry per seed, reconstructed identically
    // at scoring time from seed+params.
    let mut margin_rng = PyRandom::new(seed ^ 0x4D41_5247_494E_5F47);
    let derived_margin = 1 + margin_rng.choice_index(3);
    let margin = if options.mode == "symbols" {
        0
    } else {
        options.margin.unwrap_or(derived_margin)
    };
    let width = glyph_w + 2 * margin;
    let height = glyph_h + 2 * margin;
    // Seed-rotated distractor cycle: fresh composition per seed,
    // fully stated in the prompt by its starting offset.
    let mut rng = PyRandom::new(seed ^ 0x474C_5950_485F_4452);
    let offset = rng.choice_index(DISTRACTORS.len());
    let mut distractors: Vec<char> = DISTRACTORS.to_vec();
    distractors.rotate_left(offset);
    let mut rows = Vec::with_capacity(height);
    let mut bg_index = 0usize;
    for y in 0..height {
        let mut row = String::new();
        for x in 0..width {
            let in_glyph =
                x >= margin && x < margin + glyph_w && y >= margin && y < margin + glyph_h;
            if in_glyph {
                let cell = bitmap[y - margin].chars().nth(x - margin).unwrap_or('.');
                row.push(match cell {
                    '#' => options.ink,
                    'o' => options.dot,
                    _ => options.empty,
                });
            } else {
                row.push(distractors[bg_index % distractors.len()]);
                bg_index += 1;
            }
        }
        rows.push(row);
    }
    Ok((rows, (margin, margin, glyph_w, glyph_h)))
}

/// The glyph-drawing extension.
pub struct GlyphDrawing;

impl TaskExtension for GlyphDrawing {
    fn name(&self) -> &str {
        "glyph-drawing"
    }

    fn description(&self) -> &str {
        "draw a letter (e.g. Arabic ي) textually with symbols only, or inside a distracting mixed words+symbols composition verified as a whole"
    }

    fn uniqueness_obligation(&self) -> &str {
        "the canonical glyph bitmap comes from the semantic layer's certified table and every grid cell is fixed by the stated conditions (ink, dots, empty box, deterministic distractor cycle), so exactly one grid — the constructed ideal — satisfies the whole composition and can score verdict 1"
    }

    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        let options = GlyphOptions::parse(params)?;
        let letter = match &options.letter {
            Some(letter) => {
                // Must exist in the canonical table and in the
                // declared alphabet; never substitute. A space or
                // punctuation mark is not a letter task.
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
                letter.clone()
            }
            None => {
                let letters = alphabet_letters(&options.alphabet);
                let mut rng = PyRandom::new(seed ^ 0x4C45_5454_4552_5F50);
                letters[rng.choice_index(letters.len())].to_string()
            }
        };
        let (rows, (x0, y0, glyph_w, glyph_h)) = build_grid(seed, &options, &letter)?;
        let ideal = rows.join("\n");
        let width = rows[0].chars().count();
        let height = rows.len();
        // The canonical bitmap is taught in the prompt: without
        // it many readable drawings of the letter exist and the
        // unique ideal would be a hidden table, not a consequence
        // of the public task. This measures exact execution of a
        // stated glyph, not recall of an unstated font.
        let bitmap_text = glyph_rows(&letter)?.join("\n");
        let prompt = if options.mode == "symbols" {
            format!(
                "Draw the letter {letter:?} textually using symbols only, exactly as a {glyph_w}x{glyph_h} grid of characters: {:?} for the letter body, {:?} for its dots (if any), {:?} for empty cells. The canonical bitmap (# body, o dots, . empty) is:\n{bitmap_text}\nWrite exactly {glyph_h} lines of {glyph_w} characters, nothing else.",
                options.ink, options.dot, options.empty
            )
        } else {
            format!(
                "Draw the letter {letter:?} textually inside a distracting composition, verified as one whole grid of {width} columns and {height} rows. The letter occupies the box starting at column {x0}, row {y0} (0-based), {glyph_w} wide and {glyph_h} tall: inside the box use {:?} for the letter body, {:?} for its dots (if any), {:?} for empty cells. The canonical bitmap (# body, o dots, . empty) is:\n{bitmap_text}\n Every cell outside the box is filled, left to right and top to bottom, by cycling through this exact distractor sequence, repeating: {:?}. Write exactly {height} lines of {width} characters, nothing else.",
                options.ink,
                options.dot,
                options.empty,
                {
                    let mut rng = PyRandom::new(seed ^ 0x474C_5950_485F_4452);
                    let offset = rng.choice_index(DISTRACTORS.len());
                    let mut distractors: Vec<char> = DISTRACTORS.to_vec();
                    distractors.rotate_left(offset);
                    distractors.into_iter().collect::<String>()
                }
            )
        };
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
        let (rows, (x0, y0, glyph_w, glyph_h)) = build_grid(task.seed, &options, letter)?;
        let width = rows[0].chars().count();
        let height = rows.len();
        Ok(task.ideal == rows.join("\n")
            && task.meta("alphabet") == Some(options.alphabet.as_str())
            && task.meta("mode") == Some(options.mode.as_str())
            && task.meta("width") == Some(width.to_string().as_str())
            && task.meta("height") == Some(height.to_string().as_str())
            && task.meta("glyph_box") == Some(format!("{x0},{y0},{glyph_w},{glyph_h}").as_str())
            && task.prompt.contains(&format!("{letter:?}")))
    }

    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        let options = GlyphOptions::parse(&task.params)?;
        let letter = task
            .meta("letter")
            .ok_or("glyph-drawing task is missing letter metadata")?
            .to_string();
        let (ideal_rows, (x0, y0, glyph_w, glyph_h)) = build_grid(task.seed, &options, &letter)?;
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
        for mode in ["symbols", "mixed-distract"] {
            let task = GlyphDrawing
                .generate(7, &params(&[("letter", "ي"), ("mode", mode)]))
                .unwrap();
            assert!(task.unique);
            // The two dots of ي are present below the body.
            assert!(task.ideal.contains('o'), "{mode}: {}", task.ideal);
            assert_eq!(GlyphDrawing.score(&task, &task.ideal).unwrap().verdict, 1.0);
        }
    }

    #[test]
    fn every_alphabet_roundtrip() {
        for alphabet in ["arabic", "latin", "digits", "any"] {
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
        let (ideal_rows, (x0, y0, gw, gh)) = build_grid(task.seed, &options, "ي").unwrap();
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
        // Audit 2026-12-20 (seed 42: 9x11 grid, 14 ink cells):
        // an extra unknown row/column or a duplicated grid
        // read content+form 1/1; padding read 1/1.
        let task = GlyphDrawing.generate(42, &Vec::new()).unwrap();
        assert_eq!(fingerprint(&task.prompt, &task.ideal), "f8bb674b8b313570");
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
            (extra_row.content_score - (5.0 / 14.0)).abs() < 1e-12,
            "{} vs {}",
            extra_row.content_score,
            5.0 / 14.0
        );
        assert!(
            (extra_row.form_score - (90.0 / 99.0)).abs() < 1e-12,
            "{} vs {}",
            extra_row.form_score,
            90.0 / 99.0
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
            (extra_col.content_score - (3.0 / 14.0)).abs() < 1e-12,
            "{} vs {}",
            extra_col.content_score,
            3.0 / 14.0
        );
        assert!(
            (extra_col.form_score - (88.0 / 99.0)).abs() < 1e-12,
            "{} vs {}",
            extra_col.form_score,
            88.0 / 99.0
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
        let (ideal_rows, (x0, y0, gw, gh)) = build_grid(task.seed, &options, letter).unwrap();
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
            (boxed.content_score - (13.0 / 14.0)).abs() < 1e-12,
            "{} vs {}",
            boxed.content_score,
            13.0 / 14.0
        );
        assert!(
            (boxed.form_score - (98.0 / 99.0)).abs() < 1e-12,
            "{} vs {}",
            boxed.form_score,
            98.0 / 99.0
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
}
