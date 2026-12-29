//! Mixed-language noisy tasks (Mohamed, 2026-12-18): the
//! question is not in one language — each word comes from a
//! different language (Arabic / English / German, extensible),
//! so the model must understand meaning across languages; and
//! every word is decomposed into letters interleaved with
//! textual separator patterns/shapes (`_+_`, `-=-`, `~^~`,
//! `.:.`, … many glyph types). The answer must be produced
//! encoded in the specified separator pattern exactly. That
//! measures general linguistic intelligence, instruction
//! following and generative encoding in one task: understand
//! the question, know the answer, re-encode it under the rule.
//!
//! Questions come from the built-in dataset (over 1000
//! procedurally enumerated entries, see [`crate::dataset`]),
//! from a user-supplied data file, or both mixed
//! (`source=builtin|user|mixed`, `data_file=path`). A direct
//! `question`+`answer` pair is also accepted.
//!
//! Unique decodability: separator interleaving is positional —
//! take a content character, skip the known separator, repeat —
//! so decoding inverts encoding exactly and encoding is
//! injective (`lean/MixedLanguage.lean`); with the plain answer
//! known by construction, exactly one encoded answer (the
//! ideal) can score verdict 1. Scoring separates understanding
//! from encoding: right answer in wrong encoding, wrong answer
//! in right encoding, both wrong, undecodable.

use crate::dataset::{builtin_dataset, load_user_dataset, DatasetEntry, LANGUAGES};
use crate::extension::{
    param, reject_unknown_params, ExtensionParams, ExtensionScore, ExtensionTask, TaskExtension,
};
use crate::noise::similarity;
use engine_core::pyrng::PyRandom;

/// Separator glyph patterns available between letters. Many
/// shapes, as ordered: the difficulty is interpreting the
/// pattern, not memorizing one separator.
pub const SEPARATORS: [&str; 16] = [
    "_+_", "-=-", "~^~", ".:.", "><", "*/\\", "#_#", "@-@", "%~%", "&=&", "|+|", "<->", "=_=",
    "^-^", ".:~", "~:.",
];

/// How the separator varies across gaps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SepStyle {
    /// Same separator at every gap.
    Fixed,
    /// Separators cycle through a seed-shuffled pool.
    Alternating,
    /// Separator core repeated `1 + (gap mod 3)` times.
    Growing,
    /// Separator alternates with its mirror image.
    Mirrored,
}

impl SepStyle {
    fn parse(text: &str) -> Result<SepStyle, String> {
        match text {
            "fixed" => Ok(SepStyle::Fixed),
            "alternating" => Ok(SepStyle::Alternating),
            "growing" => Ok(SepStyle::Growing),
            "mirrored" => Ok(SepStyle::Mirrored),
            other => Err(format!(
                "unknown separator style {other:?} (expected fixed|alternating|growing|mirrored)"
            )),
        }
    }

    fn name(self) -> &'static str {
        match self {
            SepStyle::Fixed => "fixed",
            SepStyle::Alternating => "alternating",
            SepStyle::Growing => "growing",
            SepStyle::Mirrored => "mirrored",
        }
    }
}

/// Parsed, validated mixed-language options.
#[derive(Clone, Debug)]
struct MixedOptions {
    style: SepStyle,
    /// `mixed` (per-word seed choice) or one language code.
    languages: String,
    /// `builtin`, `user` or `mixed`.
    source: String,
    data_file: Option<String>,
    form: Option<String>,
    separator: Option<String>,
    question: Option<String>,
    answer: Option<String>,
}

impl MixedOptions {
    fn parse(params: &ExtensionParams) -> Result<MixedOptions, String> {
        reject_unknown_params(
            params,
            &[
                "style",
                "languages",
                "source",
                "data_file",
                "form",
                "separator",
                "question",
                "answer",
            ],
            "mixed-language",
        )?;
        let style = SepStyle::parse(param(params, "style").unwrap_or("alternating"))?;
        let languages = param(params, "languages").unwrap_or("mixed").to_string();
        if languages != "mixed" && !LANGUAGES.contains(&languages.as_str()) {
            return Err(format!(
                "unknown languages {languages:?} (expected mixed|{})",
                LANGUAGES.join("|")
            ));
        }
        let data_file = param(params, "data_file").map(|s| s.to_string());
        let source = param(params, "source")
            .unwrap_or(if data_file.is_some() {
                "mixed"
            } else {
                "builtin"
            })
            .to_string();
        if !matches!(source.as_str(), "builtin" | "user" | "mixed") {
            return Err(format!(
                "unknown source {source:?} (expected builtin|user|mixed)"
            ));
        }
        if source != "builtin" && data_file.is_none() {
            return Err(format!("source={source} needs a data_file parameter"));
        }
        let question = param(params, "question").map(|s| s.to_string());
        let answer = param(params, "answer").map(|s| s.to_string());
        if question.is_some() != answer.is_some() {
            return Err("custom mixed tasks need both question and answer parameters".into());
        }
        Ok(MixedOptions {
            style,
            languages,
            source,
            data_file,
            form: param(params, "form").map(|s| s.to_string()),
            separator: param(params, "separator").map(|s| s.to_string()),
            question,
            answer,
        })
    }
}

/// Seed-derived separator pattern.
#[derive(Clone, Debug)]
struct SepPattern {
    style: SepStyle,
    separators: Vec<String>,
}

impl SepPattern {
    #[cfg(test)]
    fn derive(seed: u64, style: SepStyle, explicit: Option<&str>) -> Result<SepPattern, String> {
        Self::derive_avoiding(seed, style, explicit, "")
    }

    /// Derive a pattern whose separator glyphs are disjoint
    /// from `avoid` (the plain answer), so the encoded answer
    /// decodes unambiguously for every seed. An explicit
    /// separator that collides is a loud error, never silently
    /// swapped.
    fn derive_avoiding(
        seed: u64,
        style: SepStyle,
        explicit: Option<&str>,
        avoid: &str,
    ) -> Result<SepPattern, String> {
        if let Some(separator) = explicit {
            if separator.is_empty() || separator.chars().any(|c| c.is_whitespace()) {
                return Err("separator must be non-empty and contain no whitespace".into());
            }
            return Ok(SepPattern {
                style,
                separators: vec![separator.to_string()],
            });
        }
        let mut rng = PyRandom::new(seed ^ 0x4D49_5845_445F_4C41);
        let mut pool: Vec<String> = SEPARATORS
            .iter()
            .filter(|sep| !sep.chars().any(|c| avoid.contains(c)))
            .map(|s| s.to_string())
            .collect();
        if pool.is_empty() {
            return Err(
                "every separator pattern collides with the answer text; supply an explicit separator"
                    .into(),
            );
        }
        rng.shuffle(&mut pool);
        Ok(SepPattern {
            style,
            separators: pool,
        })
    }

    /// Separator emitted at gap `gap` (0-based across the text).
    fn separator_at(&self, gap: usize) -> String {
        let base = &self.separators[gap % self.separators.len()];
        match self.style {
            SepStyle::Fixed => self.separators[0].clone(),
            SepStyle::Alternating => base.clone(),
            SepStyle::Growing => self.separators[0].repeat(1 + gap % 3),
            SepStyle::Mirrored => {
                if gap.is_multiple_of(2) {
                    self.separators[0].clone()
                } else {
                    self.separators[0].chars().rev().collect()
                }
            }
        }
    }

    /// All separator characters in use (for stripped decoding).
    fn separator_chars(&self) -> Vec<char> {
        let mut chars: Vec<char> = Vec::new();
        for gap in 0..self.separators.len().max(4) {
            for c in self.separator_at(gap).chars() {
                if !chars.contains(&c) {
                    chars.push(c);
                }
            }
        }
        chars
    }

    /// Encode: words joined by spaces, letters of each word
    /// joined by the gap separators.
    fn encode(&self, text: &str) -> String {
        let mut out = String::new();
        let mut gap = 0usize;
        for (word_index, word) in text.split_whitespace().enumerate() {
            if word_index > 0 {
                out.push(' ');
            }
            for (i, c) in word.chars().enumerate() {
                if i > 0 {
                    out.push_str(&self.separator_at(gap));
                    gap += 1;
                }
                out.push(c);
            }
        }
        out
    }

    /// Positional decode: content character, exact separator,
    /// repeat. Returns decoded text and exact well-formedness.
    fn decode(&self, text: &str) -> (String, bool) {
        let mut words = Vec::new();
        let mut gap = 0usize;
        let mut well_formed = true;
        for word in text.split_whitespace() {
            let chars: Vec<char> = word.chars().collect();
            let mut decoded = String::new();
            let mut i = 0usize;
            while i < chars.len() {
                decoded.push(chars[i]);
                i += 1;
                if i < chars.len() {
                    let separator: Vec<char> = self.separator_at(gap).chars().collect();
                    gap += 1;
                    if chars[i..].starts_with(&separator) && i + separator.len() < chars.len() {
                        i += separator.len();
                    } else {
                        // Malformed: recover remaining characters
                        // that are not separator glyphs so the
                        // diagnostic shows what was meant.
                        well_formed = false;
                        let sep_chars = self.separator_chars();
                        for c in &chars[i..] {
                            if !sep_chars.contains(c) {
                                decoded.push(*c);
                            }
                        }
                        i = chars.len();
                    }
                }
            }
            words.push(decoded);
        }
        (words.join(" "), well_formed)
    }

    /// Lenient decode: strip separator glyphs. Catches a right
    /// answer sent plain or under the wrong pattern.
    fn decode_stripped(&self, text: &str) -> String {
        let sep_chars = self.separator_chars();
        text.chars()
            .filter(|c| !sep_chars.contains(c))
            .collect::<String>()
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
    }

    /// Exact rule stated in the prompt: fully specified task.
    fn rule_text(&self) -> String {
        let base = match self.style {
            SepStyle::Fixed => format!(
                "between every two consecutive characters of a whitespace-separated token (letters, digits, or punctuation) stands exactly the separator {:?}",
                self.separators[0]
            ),
            SepStyle::Alternating => format!(
                "between the characters of a whitespace-separated token (letters, digits, or punctuation) stand separators cycling in this exact order, then repeating: {}",
                self.separators
                    .iter()
                    .map(|s| format!("{s:?}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            ),
            SepStyle::Growing => format!(
                "between the characters of a whitespace-separated token (letters, digits, or punctuation) stands the separator {:?} repeated 1, then 2, then 3 times by gap position, then repeating",
                self.separators[0]
            ),
            SepStyle::Mirrored => format!(
                "between the characters of a whitespace-separated token (letters, digits, or punctuation) the separator alternates {:?}, {:?}, {:?}, … (itself, then its mirror image)",
                self.separators[0],
                self.separators[0].chars().rev().collect::<String>(),
                self.separators[0]
            ),
        };
        format!("{base}; gaps are counted across the whole text from the first gap and restart from the beginning when encoding the answer")
    }
}

/// Per-word language indices for rendering. `mixed` chooses by
/// seed and guarantees at least two languages appear when the
/// question has at least two word slots.
fn language_plan(seed: u64, languages: &str, slots: usize, word_slots: &[usize]) -> Vec<usize> {
    if languages != "mixed" {
        let index = LANGUAGES.iter().position(|l| l == &languages).unwrap_or(1);
        return vec![index; slots];
    }
    let mut rng = PyRandom::new(seed ^ 0x4C41_4E47_5F50_4C41);
    let mut plan: Vec<usize> = (0..slots)
        .map(|_| rng.choice_index(LANGUAGES.len()))
        .collect();
    // Guarantee at least two languages among the word slots
    // themselves (literals do not count as a language).
    if word_slots.len() >= 2 {
        let first = plan[word_slots[0]];
        if word_slots.iter().all(|i| plan[*i] == first) {
            let last = *word_slots.last().unwrap();
            plan[last] = (first + 1) % LANGUAGES.len();
        }
    }
    plan
}

/// Select the dataset entry for a seed under the options.
/// Index selection is seed-modulo-pool, so consecutive seeds
/// walk distinct entries until the pool is exhausted; the
/// separator/language pattern also varies with the seed, and
/// strict-distinct batteries reject any duplicate regardless.
fn select_entry(seed: u64, options: &MixedOptions) -> Result<(DatasetEntry, usize, usize), String> {
    if let (Some(question), Some(answer)) = (&options.question, &options.answer) {
        return Ok((
            DatasetEntry {
                form: "custom".into(),
                tokens: question
                    .split_whitespace()
                    .map(|w| crate::dataset::Token::Literal(w.to_string()))
                    .collect(),
                answer: answer.clone(),
            },
            0,
            1,
        ));
    }
    let mut pool: Vec<DatasetEntry> = Vec::new();
    if options.source != "user" {
        pool.extend(builtin_dataset());
    }
    if options.source != "builtin" {
        let path = options.data_file.as_deref().unwrap_or_default();
        pool.extend(load_user_dataset(path)?);
    }
    if let Some(form) = &options.form {
        pool.retain(|entry| &entry.form == form);
        if pool.is_empty() {
            return Err(format!(
                "no dataset entries with form {form:?} in source {:?}",
                options.source
            ));
        }
    }
    if pool.is_empty() {
        // An empty user dataset is a loud error, not a
        // modulo-by-zero panic (audit 2026-12-20).
        return Err(format!("no dataset entries in source {:?}", options.source));
    }
    let index = (seed % pool.len() as u64) as usize;
    let pool_size = pool.len();
    Ok((pool.into_iter().nth(index).unwrap(), index, pool_size))
}

/// The mixed-language extension.
pub struct MixedLanguage;

impl TaskExtension for MixedLanguage {
    fn name(&self) -> &str {
        "mixed-language"
    }

    fn description(&self) -> &str {
        "each question word from a different language, letters interleaved with separator glyph patterns; answer re-encoded in the specified pattern: general linguistic intelligence + instruction following + encoding"
    }

    fn uniqueness_obligation(&self) -> &str {
        "separator interleaving is injective with positional decoding decode(encode(x))=x for every style (lean/MixedLanguage.lean), the plain answer is known by construction from the dataset entry, so exactly one encoded answer — the ideal — can score verdict 1; dataset entries are pairwise distinct and batteries are strict-distinct"
    }

    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        let options = MixedOptions::parse(params)?;
        let (entry, entry_index, pool_size) = select_entry(seed, &options)?;
        let pattern = SepPattern::derive_avoiding(
            seed,
            options.style,
            options.separator.as_deref(),
            &entry.answer,
        )?;
        let word_slots: Vec<usize> = entry
            .tokens
            .iter()
            .enumerate()
            .filter(|(_, token)| token.is_word())
            .map(|(i, _)| i)
            .collect();
        let plan = language_plan(seed, &options.languages, entry.tokens.len(), &word_slots);
        let plain_question = entry.render(&plan);
        let plain_answer = entry.answer.clone();
        if plain_question.trim().is_empty() || plain_answer.trim().is_empty() {
            return Err("mixed-language question and answer must be non-empty".into());
        }
        // The answer must encode unambiguously: it may not
        // contain separator glyphs in use.
        let sep_chars = pattern.separator_chars();
        for c in plain_answer.chars() {
            if sep_chars.contains(&c) {
                return Err(format!(
                    "answer contains separator glyph {c:?} in use by this pattern; choose another seed, style or separator so decoding stays unambiguous"
                ));
            }
        }
        let encoded_question = pattern.encode(&plain_question);
        let ideal = pattern.encode(&plain_answer);
        // Witness check by construction.
        let (decoded, well_formed) = pattern.decode(&ideal);
        if !well_formed
            || decoded
                != plain_answer
                    .split_whitespace()
                    .collect::<Vec<_>>()
                    .join(" ")
        {
            return Err("internal error: ideal does not decode to the known answer".into());
        }
        let languages_used: Vec<&str> = {
            let mut used: Vec<&str> = Vec::new();
            for (token, lang) in entry.tokens.iter().zip(plan.iter()) {
                if token.is_word() && !used.contains(&LANGUAGES[*lang]) {
                    used.push(LANGUAGES[*lang]);
                }
            }
            used
        };
        let prompt = format!(
            "The following question mixes languages word by word (Arabic, English and German may all appear), and every whitespace-separated token is decomposed into characters (letters, digits, or punctuation) interleaved with separator patterns. Rule: {}. Spaces between words are unchanged. Understand the question across its languages, answer it, then write your answer encoded by exactly the same separator rule. Write only the encoded answer, with no explanation.\n{}",
            pattern.rule_text(),
            encoded_question
        );
        Ok(ExtensionTask {
            extension: self.name().to_string(),
            seed,
            params: params.clone(),
            prompt,
            ideal,
            unique: true,
            metadata: vec![
                ("style".into(), options.style.name().into()),
                ("languages".into(), options.languages.clone()),
                ("languages_used".into(), languages_used.join(",")),
                ("source".into(), options.source.clone()),
                ("form".into(), entry.form.clone()),
                ("entry_index".into(), entry_index.to_string()),
                ("pool_size".into(), pool_size.to_string()),
                ("plain_question".into(), plain_question),
                ("canonical_question".into(), entry.canonical_question()),
                ("plain_answer".into(), plain_answer),
                ("encoded_question".into(), encoded_question),
            ],
        })
    }

    /// Specialized certificate: re-select the dataset entry,
    /// re-render its language plan, re-derive separators, and
    /// bind prompt/metadata/ideal to that reconstruction.
    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        if !task.unique || task.extension != self.name() {
            return Ok(false);
        }
        let options = MixedOptions::parse(&task.params)?;
        let (entry, entry_index, pool_size) = select_entry(task.seed, &options)?;
        let pattern = SepPattern::derive_avoiding(
            task.seed,
            options.style,
            options.separator.as_deref(),
            &entry.answer,
        )?;
        let word_slots: Vec<usize> = entry
            .tokens
            .iter()
            .enumerate()
            .filter(|(_, token)| token.is_word())
            .map(|(i, _)| i)
            .collect();
        let plan = language_plan(
            task.seed,
            &options.languages,
            entry.tokens.len(),
            &word_slots,
        );
        let plain_question = entry.render(&plan);
        let encoded_question = pattern.encode(&plain_question);
        let ideal = pattern.encode(&entry.answer);
        let (decoded, well_formed) = pattern.decode(&ideal);
        let normalized = entry
            .answer
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ");
        let sep_chars = pattern.separator_chars();
        Ok(well_formed
            && decoded == normalized
            && !entry.answer.chars().any(|c| sep_chars.contains(&c))
            && task.ideal == ideal
            && task.meta("style") == Some(options.style.name())
            && task.meta("languages") == Some(options.languages.as_str())
            && task.meta("source") == Some(options.source.as_str())
            && task.meta("form") == Some(entry.form.as_str())
            && task.meta("entry_index") == Some(entry_index.to_string().as_str())
            && task.meta("pool_size") == Some(pool_size.to_string().as_str())
            && task.meta("plain_question") == Some(plain_question.as_str())
            && task.meta("canonical_question") == Some(entry.canonical_question().as_str())
            && task.meta("plain_answer") == Some(entry.answer.as_str())
            && task.meta("encoded_question") == Some(encoded_question.as_str())
            && task.prompt.contains(&pattern.rule_text())
            && task.prompt.ends_with(&encoded_question))
    }

    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        let options = MixedOptions::parse(&task.params)?;
        let plain_answer = task
            .meta("plain_answer")
            .ok_or("mixed-language task is missing plain_answer metadata")?
            .to_string();
        let pattern = SepPattern::derive_avoiding(
            task.seed,
            options.style,
            options.separator.as_deref(),
            &plain_answer,
        )?;
        let submitted = answer.trim();
        if answer == task.ideal {
            return Ok(ExtensionScore {
                verdict: 1.0,
                content_score: 1.0,
                form_score: 1.0,
                classification: "exact".into(),
                decoded_answer: Some(plain_answer),
            });
        }
        let (decoded_positional, well_formed) = pattern.decode(submitted);
        let decoded_stripped = pattern.decode_stripped(submitted);
        // Audit 2026-12-20: stripped decoding removes every
        // separator glyph, so extra separator ink glued to
        // either end of a token (never emitted by any encoding)
        // used to keep content at 1.0. The stripped candidate
        // only counts when no separator glyph sits at a token
        // boundary; internal wrong-pattern separators still do.
        let sep_chars = pattern.separator_chars();
        let boundary_ink = submitted.split_whitespace().any(|token| {
            token.chars().next().is_some_and(|c| sep_chars.contains(&c))
                || token.chars().last().is_some_and(|c| sep_chars.contains(&c))
        });
        let submitted_owned = submitted.to_string();
        // Boundary ink also invalidates the positional decode:
        // its malformed-recovery path erases separator glyphs
        // in the remainder, which would hide the extra ink.
        let candidates = if boundary_ink {
            vec![&submitted_owned]
        } else {
            vec![&decoded_positional, &decoded_stripped, &submitted_owned]
        };
        let content_score = candidates
            .iter()
            .map(|c| similarity(c, &plain_answer))
            .fold(0.0f64, f64::max);
        let content_correct = candidates.contains(&&plain_answer);
        // Empty answers, decoded content carrying separator
        // glyphs, and whitespace padding around an otherwise
        // exact encoding never read as perfect form.
        let re_encoded = pattern.encode(&decoded_positional);
        let decoded_clean = !decoded_positional.is_empty()
            && !decoded_positional.chars().any(|c| sep_chars.contains(&c));
        let mut form_score = if submitted.is_empty() {
            0.0
        } else if well_formed && decoded_clean && submitted == re_encoded {
            1.0
        } else {
            similarity(submitted, &re_encoded).min(similarity(submitted, &task.ideal))
        };
        if answer != submitted || (content_score == 1.0 && form_score == 1.0) {
            form_score = form_score.min(0.99);
        }
        let classification = if submitted.is_empty() || decoded_positional.is_empty() {
            "undecodable"
        } else if content_correct {
            "right_answer_wrong_encoding"
        } else if well_formed && submitted == re_encoded {
            "wrong_answer_right_encoding"
        } else {
            "both_wrong"
        };
        Ok(ExtensionScore {
            verdict: 0.0,
            content_score,
            form_score,
            classification: classification.into(),
            decoded_answer: Some(decoded_positional),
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
    fn roundtrip_every_style_and_language_mode() {
        for style in ["fixed", "alternating", "growing", "mirrored"] {
            for languages in ["mixed", "ar", "en", "de"] {
                for seed in [1u64, 42, 1000] {
                    let task = MixedLanguage
                        .generate(seed, &params(&[("style", style), ("languages", languages)]))
                        .unwrap();
                    assert!(task.unique);
                    let score = MixedLanguage.score(&task, &task.ideal).unwrap();
                    assert_eq!(score.verdict, 1.0, "{style}/{languages}/{seed}");
                    assert_eq!(score.classification, "exact");
                }
            }
        }
    }

    #[test]
    fn mixed_mode_uses_multiple_languages() {
        let mut multi = 0;
        for seed in 0..40u64 {
            let task = MixedLanguage.generate(seed, &Vec::new()).unwrap();
            let used = task.meta("languages_used").unwrap();
            if used.contains(',') {
                multi += 1;
            }
        }
        assert!(multi >= 30, "only {multi}/40 tasks mixed languages");
    }

    #[test]
    fn encode_decode_roundtrip_direct() {
        for style in [
            SepStyle::Fixed,
            SepStyle::Alternating,
            SepStyle::Growing,
            SepStyle::Mirrored,
        ] {
            let pattern = SepPattern::derive(99, style, None).unwrap();
            for text in ["105", "hello world", "a", "شمس Sonne"] {
                let encoded = pattern.encode(text);
                let (decoded, well_formed) = pattern.decode(&encoded);
                assert!(well_formed, "{style:?} {text:?} -> {encoded:?}");
                assert_eq!(decoded, text, "{style:?}");
            }
        }
        // Explicit separator from Mohamed's example shape.
        let pattern = SepPattern::derive(1, SepStyle::Fixed, Some("_+_")).unwrap();
        assert_eq!(pattern.encode("ab cd"), "a_+_b c_+_d");
    }

    #[test]
    fn scoring_separates_understanding_from_encoding() {
        let task = MixedLanguage
            .generate(42, &params(&[("style", "fixed"), ("separator", "_+_")]))
            .unwrap();
        assert!(task
            .prompt
            .contains("characters of a whitespace-separated token"));
        assert!(task
            .prompt
            .contains("restart from the beginning when encoding the answer"));
        assert!(!task.prompt.contains("consecutive letters"));
        let plain = task.meta("plain_answer").unwrap().to_string();
        let score = MixedLanguage.score(&task, &plain).unwrap();
        assert_eq!(score.classification, "right_answer_wrong_encoding");
        assert_eq!(score.content_score, 1.0);
        let pattern = SepPattern::derive(42, SepStyle::Fixed, Some("_+_")).unwrap();
        let wrong = pattern.encode("999999");
        let score = MixedLanguage.score(&task, &wrong).unwrap();
        assert_eq!(score.classification, "wrong_answer_right_encoding");
        assert_eq!(score.form_score, 1.0);
        assert_eq!(
            MixedLanguage.score(&task, "zzz").unwrap().classification,
            "both_wrong"
        );
        assert_eq!(
            MixedLanguage.score(&task, " ").unwrap().classification,
            "undecodable"
        );
    }

    #[test]
    fn user_data_source_and_mixed_source() {
        let dir = std::env::temp_dir().join("mizan-mixed-test");
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("questions.json");
        std::fs::write(
            &path,
            r#"[{"question":"ما عاصمة اليابان؟","answer":"طوكيو"},
                {"question":"What is the capital of Italy?","answer":"Rome"}]"#,
        )
        .unwrap();
        let path = path.to_string_lossy().to_string();
        for source in ["user", "mixed"] {
            let task = MixedLanguage
                .generate(
                    3,
                    &params(&[("source", source), ("data_file", path.as_str())]),
                )
                .unwrap();
            assert_eq!(
                MixedLanguage.score(&task, &task.ideal).unwrap().verdict,
                1.0
            );
            if source == "user" {
                assert_eq!(task.meta("pool_size"), Some("2"));
            } else {
                let pool: usize = task.meta("pool_size").unwrap().parse().unwrap();
                assert!(pool > 1000, "mixed pool {pool}");
            }
        }
        // Loud rejections.
        assert!(MixedLanguage
            .generate(1, &params(&[("source", "user")]))
            .is_err());
        assert!(MixedLanguage
            .generate(1, &params(&[("form", "no-such-form")]))
            .is_err());
        assert!(MixedLanguage
            .generate(1, &params(&[("bogus", "x")]))
            .is_err());
    }

    #[test]
    fn registry_validation_and_battery_distinct() {
        let registry = Registry::with_builtins();
        let report = registry.validate("mixed-language", 1000, 8).unwrap();
        assert!(report.valid, "{:?}", report.violations);
        // BLUE A (2026-12-28): default built-in issuance is
        // refused by the memorized-template gate; the
        // distinct-battery contract is exercised on a custom
        // question outside the memorized dataset.
        assert!(registry
            .generate_battery("mixed-language", 5000, 16, &Vec::new(), 64)
            .is_err());
        let battery = registry
            .generate_battery(
                "mixed-language",
                5000,
                16,
                &params(&[
                    ("question", "Which planet is known as the red planet today"),
                    ("answer", "Mars"),
                ]),
                64,
            )
            .unwrap();
        assert_eq!(battery.tasks.len(), 16);
        let mut seen = std::collections::HashSet::new();
        for task in &battery.tasks {
            assert!(seen.insert((task.prompt.clone(), task.ideal.clone())));
            assert!(task.unique);
        }
    }

    fn fingerprint(prompt: &str, ideal: &str) -> String {
        let h = engine_core::fnv1a_of(prompt.bytes().chain([0xff]).chain(ideal.bytes()));
        format!("{h:016x}")
    }

    #[test]
    fn boundary_separator_ink_and_empty_never_read_perfect() {
        // Audit 2026-12-20: separator ink glued to either end
        // read content 1.0 (stripped and positional recovery
        // both erased it), padding read 1/1, empty form 1.0.
        let task = MixedLanguage
            .generate(
                42,
                &params(&[
                    ("question", "Capital of France?"),
                    ("answer", "Paris"),
                    ("style", "fixed"),
                    ("separator", "_+_"),
                ]),
            )
            .unwrap();
        assert_eq!(task.ideal, "P_+_a_+_r_+_i_+_s");
        assert_eq!(fingerprint(&task.prompt, &task.ideal), "277f660ef2060399");
        let seeded = MixedLanguage.generate(42, &Vec::new()).unwrap();
        assert_eq!(
            fingerprint(&seeded.prompt, &seeded.ideal),
            "1c6259bb9beed257"
        );
        let exact = MixedLanguage.score(&task, &task.ideal).unwrap();
        assert_eq!(
            (exact.verdict, exact.content_score, exact.form_score),
            (1.0, 1.0, 1.0)
        );
        let pad = MixedLanguage
            .score(&task, &format!("\n{} \n", task.ideal))
            .unwrap();
        assert_eq!(
            (pad.verdict, pad.content_score, pad.form_score),
            (0.0, 1.0, 0.99)
        );
        let empty = MixedLanguage.score(&task, "").unwrap();
        assert_eq!(
            (empty.verdict, empty.content_score, empty.form_score),
            (0.0, 0.0, 0.0)
        );
        let trailing = MixedLanguage
            .score(&task, &format!("{}_+_+++___", task.ideal))
            .unwrap();
        assert_eq!(trailing.verdict, 0.0);
        assert!(
            (trailing.content_score - (5.0 / 26.0)).abs() < 1e-12,
            "{} vs {}",
            trailing.content_score,
            5.0 / 26.0
        );
        assert!(trailing.form_score < 1.0);
        for answer in [
            format!("_+_{}", task.ideal),
            format!("{} _+_", task.ideal),
            format!("{}\u{20ac}\u{20ac}\u{20ac}", task.ideal),
        ] {
            let s = MixedLanguage.score(&task, &answer).unwrap();
            assert_eq!(s.verdict, 0.0, "{answer:?}");
            assert!(
                s.content_score < 1.0,
                "{answer:?} content {}",
                s.content_score
            );
            assert!(s.form_score < 1.0, "{answer:?} form {}", s.form_score);
        }
        // Residual by design, as in noise: correctly encoded
        // longer text keeps form 1.0, content below 1.
        let dup = MixedLanguage
            .score(&task, &format!("{} {}", task.ideal, task.ideal))
            .unwrap();
        assert_eq!((dup.verdict, dup.form_score), (0.0, 1.0));
        assert!(
            (dup.content_score - (5.0 / 11.0)).abs() < 1e-12,
            "{} vs {}",
            dup.content_score,
            5.0 / 11.0
        );
        let huge = MixedLanguage
            .score(&task, &"\u{20ac}".repeat(20_000))
            .unwrap();
        assert_eq!(
            (huge.verdict, huge.content_score, huge.form_score),
            (0.0, 0.0, 0.0)
        );
        let mut tampered = task.clone();
        tampered.metadata.retain(|(k, _)| k != "plain_answer");
        assert!(MixedLanguage.score(&tampered, &task.ideal).is_err());
        assert!(MixedLanguage
            .generate(1, &params(&[("separator", " ")]))
            .is_err());
        // Empty user dataset: loud error, not modulo-by-zero.
        let dir = std::env::temp_dir().join("mizan-mixed-empty-audit");
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("empty.json");
        std::fs::write(&path, "[]").unwrap();
        let path = path.to_string_lossy().to_string();
        assert!(MixedLanguage
            .generate(
                1,
                &params(&[("source", "user"), ("data_file", path.as_str())])
            )
            .is_err());
    }
}
