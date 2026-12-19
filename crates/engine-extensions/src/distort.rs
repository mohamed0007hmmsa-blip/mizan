//! One-letter distortion (Mohamed, 2026-12-18): exactly one
//! letter is distorted in every word of the sentence. A random
//! letter is taken from the first word and inserted into (or
//! substituted into) each following word — and inverse/chain
//! variants. The rule is stated explicitly in the prompt, but
//! neither the donor letter nor the positions are stated: the
//! model must recover the intended words from sentence context,
//! answer, and distort its answer the same way. That breaks
//! memorization (every seed distorts differently) and brute
//! counting (there is no separator pattern to count; the foreign
//! letter hides inside real words), and requires contextual
//! linguistic intelligence.
//!
//! Unique decodability for the engine: positions and donor
//! letter are seed-derived and known to the engine; insertion
//! decoding removes the character at the known position
//! (round-trip exact, encoding injective given position+letter),
//! substitution replaces the known position. Exactly one letter
//! per word is distorted (length +1 for insertion, Hamming
//! distance 1 for substitution) — `lean/LetterDistortion.lean`.
//! The plain answer is known by construction, so exactly one
//! distorted answer (the ideal) scores verdict 1.

use crate::dataset::{builtin_dataset, DatasetEntry, LANGUAGES};
use crate::extension::{
    param, reject_unknown_params, ExtensionParams, ExtensionScore, ExtensionTask, TaskExtension,
};
use crate::noise::similarity;
use engine_core::pyrng::PyRandom;

/// Distortion mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    /// Donor letter from first word inserted into each later word.
    Insert,
    /// Donor letter from first word substituted into each later word.
    Substitute,
    /// Donor letter from last word inserted into each earlier word.
    InverseInsert,
    /// Donor letter from last word substituted into each earlier word.
    InverseSubstitute,
    /// Each word donates a letter inserted into the next word.
    ChainInsert,
    /// Each word donates a letter substituted into the next word.
    ChainSubstitute,
}

impl Mode {
    fn parse(text: &str) -> Result<Mode, String> {
        match text {
            "insert" => Ok(Mode::Insert),
            "substitute" => Ok(Mode::Substitute),
            "inverse-insert" => Ok(Mode::InverseInsert),
            "inverse-substitute" => Ok(Mode::InverseSubstitute),
            "chain-insert" => Ok(Mode::ChainInsert),
            "chain-substitute" => Ok(Mode::ChainSubstitute),
            other => Err(format!(
                "unknown distortion mode {other:?} (expected insert|substitute|inverse-insert|inverse-substitute|chain-insert|chain-substitute)"
            )),
        }
    }
    fn name(self) -> &'static str {
        match self {
            Mode::Insert => "insert",
            Mode::Substitute => "substitute",
            Mode::InverseInsert => "inverse-insert",
            Mode::InverseSubstitute => "inverse-substitute",
            Mode::ChainInsert => "chain-insert",
            Mode::ChainSubstitute => "chain-substitute",
        }
    }
    fn is_insert(self) -> bool {
        matches!(self, Mode::Insert | Mode::InverseInsert | Mode::ChainInsert)
    }
    fn rule_text(self) -> &'static str {
        match self {
            Mode::Insert => "one letter was taken from the first word of the question and inserted into every following word (exactly one inserted letter per word; numbers are unchanged; the first word itself is clean)",
            Mode::Substitute => "one letter was taken from the first word of the question and substituted for exactly one letter in every following word (numbers are unchanged; the first word itself is clean)",
            Mode::InverseInsert => "one letter was taken from the last word of the question and inserted into every earlier word (exactly one inserted letter per word; numbers are unchanged; the last word itself is clean)",
            Mode::InverseSubstitute => "one letter was taken from the last word of the question and substituted for exactly one letter in every earlier word (numbers are unchanged; the last word itself is clean)",
            Mode::ChainInsert => "each word of the question donated one of its letters, inserted into the next word (exactly one inserted letter per word after the first; numbers are unchanged; the first word itself is clean)",
            Mode::ChainSubstitute => "each word of the question donated one of its letters, substituted for exactly one letter in the next word (numbers are unchanged; the first word itself is clean)",
        }
    }
    fn answer_rule(self) -> &'static str {
        match self {
            Mode::Insert | Mode::InverseInsert => {
                "write your answer with that same donor letter inserted into it exactly once (if the answer is a number, insert the letter among its digits)"
            }
            Mode::Substitute | Mode::InverseSubstitute => {
                "write your answer with that same donor letter substituted for exactly one of its letters (if the answer is a number, insert the letter among its digits instead)"
            }
            Mode::ChainInsert => {
                "write your answer with one letter taken from the last word of the question inserted into it exactly once (if the answer is a number, insert the letter among its digits)"
            }
            Mode::ChainSubstitute => {
                "write your answer with one letter taken from the last word of the question substituted for exactly one of its letters (if the answer is a number, insert the letter among its digits instead)"
            }
        }
    }
}

fn is_word_token(word: &str) -> bool {
    word.chars().count() >= 2 && word.chars().all(|c| c.is_alphabetic())
}

/// Distort one word with `donor`; returns (distorted, position).
/// Insertion position is interior when possible; substitution
/// picks a position whose letter differs from the donor so the
/// distortion is exactly one visible letter.
fn distort_word(word: &str, donor: char, insert: bool, rng: &mut PyRandom) -> (String, usize) {
    let chars: Vec<char> = word.chars().collect();
    if insert {
        let pos = if chars.len() >= 2 {
            1 + rng.choice_index(chars.len() - 1)
        } else {
            rng.choice_index(chars.len() + 1)
        };
        let mut out = chars.clone();
        out.insert(pos, donor);
        (out.into_iter().collect(), pos)
    } else {
        let candidates: Vec<usize> = (0..chars.len()).filter(|i| chars[*i] != donor).collect();
        let pos = if candidates.is_empty() {
            rng.choice_index(chars.len())
        } else {
            candidates[rng.choice_index(candidates.len())]
        };
        let mut out = chars.clone();
        out[pos] = donor;
        (out.into_iter().collect(), pos)
    }
}

struct Distorted {
    text: String,
    /// Donor letter applied to the answer.
    answer_donor: char,
    answer_pos: usize,
    answer_insert: bool,
    donors: String,
    positions: String,
}

fn distort_sentence(
    plain_question: &str,
    plain_answer: &str,
    mode: Mode,
    seed: u64,
) -> Result<(Distorted, String), String> {
    let words: Vec<&str> = plain_question.split_whitespace().collect();
    let word_idx: Vec<usize> = words
        .iter()
        .enumerate()
        .filter(|(_, w)| is_word_token(w))
        .map(|(i, _)| i)
        .collect();
    if word_idx.len() < 2 {
        return Err("one-letter distortion needs at least two alphabetic words".into());
    }
    let mut rng = PyRandom::new(seed ^ 0x4449_5354_4F52_5401);
    let anchor = match mode {
        Mode::InverseInsert | Mode::InverseSubstitute => *word_idx.last().unwrap(),
        _ => word_idx[0],
    };
    let pick_letter = |rng: &mut PyRandom, word: &str| -> char {
        let letters: Vec<char> = word.chars().collect();
        letters[rng.choice_index(letters.len())]
    };
    let anchor_donor = pick_letter(&mut rng, words[anchor]);
    let mut out: Vec<String> = words.iter().map(|w| w.to_string()).collect();
    let mut donors = Vec::new();
    let mut positions = Vec::new();
    let mut prev_word: Option<usize> = None;
    for &i in &word_idx {
        if i == anchor && !matches!(mode, Mode::ChainInsert | Mode::ChainSubstitute) {
            prev_word = Some(i);
            continue;
        }
        if matches!(mode, Mode::ChainInsert | Mode::ChainSubstitute) && prev_word.is_none() {
            prev_word = Some(i);
            continue;
        }
        let donor = match mode {
            Mode::ChainInsert | Mode::ChainSubstitute => {
                pick_letter(&mut rng, words[prev_word.unwrap()])
            }
            _ => anchor_donor,
        };
        let (distorted, pos) = distort_word(words[i], donor, mode.is_insert(), &mut rng);
        out[i] = distorted;
        donors.push(donor.to_string());
        positions.push(pos.to_string());
        prev_word = Some(i);
    }
    // Answer distortion: donor per mode; numeric answers always
    // get an insertion so the digits survive.
    let answer_donor = match mode {
        Mode::ChainInsert | Mode::ChainSubstitute => {
            pick_letter(&mut rng, words[*word_idx.last().unwrap()])
        }
        _ => anchor_donor,
    };
    let answer_insert = mode.is_insert() || !plain_answer.chars().any(|c| c.is_alphabetic());
    let mut ideal_parts = Vec::new();
    let mut answer_pos = 0usize;
    for (j, part) in plain_answer.split_whitespace().enumerate() {
        if part.chars().count() >= 1 && part.chars().all(|c| c.is_alphanumeric()) {
            let (d, pos) = distort_word(part, answer_donor, answer_insert, &mut rng);
            if j == 0 {
                answer_pos = pos;
            }
            ideal_parts.push(d);
        } else {
            ideal_parts.push(part.to_string());
        }
    }
    Ok((
        Distorted {
            text: out.join(" "),
            answer_donor,
            answer_pos,
            answer_insert,
            donors: donors.join(","),
            positions: positions.join(","),
        },
        ideal_parts.join(" "),
    ))
}

/// The one-letter distortion extension.
pub struct LetterDistortion;

impl TaskExtension for LetterDistortion {
    fn name(&self) -> &str {
        "noise-distort-letter"
    }
    fn description(&self) -> &str {
        "exactly one letter distorted per word in sentence context (donor letter from first/last/previous word, position unstated): recover meaning from context, answer, distort the answer the same way; breaks memorization and brute counting"
    }
    fn uniqueness_obligation(&self) -> &str {
        "donor letter and positions are seed-derived and engine-known; insertion decoding removes the character at the known position (round-trip exact, injective given position+letter) and substitution replaces the known position, exactly one letter per word (lean/LetterDistortion.lean); the plain answer is known by construction, the plain answer is unique and verdict 1 accepts exactly its valid one-letter distortions with the correct donor letter (any position, since position is unstated) — the ideal is the canonical representative"
    }

    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        reject_unknown_params(
            params,
            &["mode", "languages", "form", "question", "answer"],
            self.name(),
        )?;
        let mode = Mode::parse(param(params, "mode").unwrap_or("insert"))?;
        let languages = param(params, "languages").unwrap_or("mixed").to_string();
        if languages != "mixed" && !LANGUAGES.contains(&languages.as_str()) {
            return Err(format!(
                "unknown languages {languages:?} (expected mixed|{})",
                LANGUAGES.join("|")
            ));
        }
        let (plain_question, plain_answer, form) =
            if let (Some(q), Some(a)) = (param(params, "question"), param(params, "answer")) {
                (q.to_string(), a.to_string(), "custom".to_string())
            } else if param(params, "question").is_some() || param(params, "answer").is_some() {
                return Err("custom distortion tasks need both question and answer".into());
            } else {
                let mut pool: Vec<DatasetEntry> = builtin_dataset();
                if let Some(form) = param(params, "form") {
                    pool.retain(|e| e.form == form);
                    if pool.is_empty() {
                        return Err(format!("no dataset entries with form {form:?}"));
                    }
                }
                let entry = &pool[(seed % pool.len() as u64) as usize];
                // Per-word language plan (mixed guarantees >=2).
                let slots = entry.tokens.len();
                let plan: Vec<usize> = if languages == "mixed" {
                    let mut rng = PyRandom::new(seed ^ 0x4449_5354_4C41_4E47);
                    let mut plan: Vec<usize> = (0..slots)
                        .map(|_| rng.choice_index(LANGUAGES.len()))
                        .collect();
                    let word_slots: Vec<usize> = entry
                        .tokens
                        .iter()
                        .enumerate()
                        .filter(|(_, t)| t.is_word())
                        .map(|(i, _)| i)
                        .collect();
                    if word_slots.len() >= 2 {
                        let first = plan[word_slots[0]];
                        if word_slots.iter().all(|i| plan[*i] == first) {
                            let last = *word_slots.last().unwrap();
                            plan[last] = (first + 1) % LANGUAGES.len();
                        }
                    }
                    plan
                } else {
                    vec![LANGUAGES.iter().position(|l| l == &languages).unwrap_or(1); slots]
                };
                (
                    entry.render(&plan),
                    entry.answer.clone(),
                    entry.form.clone(),
                )
            };
        // Fairness: parity answers follow the question language
        // (dataset stores English); mixed mode states English.
        let plain_answer = if form == "parity" {
            match (languages.as_str(), plain_answer.as_str()) {
                ("ar", "even") => "زوجي".to_string(),
                ("ar", "odd") => "فردي".to_string(),
                ("de", "even") => "gerade".to_string(),
                ("de", "odd") => "ungerade".to_string(),
                _ => plain_answer,
            }
        } else {
            plain_answer
        };
        if plain_question.trim().is_empty() || plain_answer.trim().is_empty() {
            return Err("distortion question and answer must be non-empty".into());
        }
        let (distorted, ideal) = distort_sentence(&plain_question, &plain_answer, mode, seed)?;
        let example = match mode {
            Mode::Insert | Mode::InverseInsert | Mode::ChainInsert => {
                "Worked example (insertion): the clean question \"Which larger 31 or 13\" with donor letter i taken from \"Which\" becomes \"Which liarger 31 oir 13\" — i inserted into larger and into or; the answer 31 is written with i inserted: 3i1."
            }
            Mode::Substitute | Mode::InverseSubstitute | Mode::ChainSubstitute => {
                "Worked example (substitution): the clean question \"What half 14\" with donor letter t taken from \"What\" becomes \"What talf 14\" — t substituted for h in half; the answer 7 is written with t inserted among its digits: 7t."
            }
        };
        let prompt = format!(
            "The following question has exactly one letter distorted in every word: {}. The mechanism is exactly this and nothing else; only the donor letter and the distorted positions are unstated, and both are recoverable from the sentence context because exactly one letter per word is foreign and the intended words must make a meaningful question (languages may mix word by word). {} Answer the question, then {}. Any position for the distorted letter in your answer is accepted. Write only the distorted answer, with no explanation.{}{}",
            mode.rule_text(),
            example,
            mode.answer_rule(),
            if form == "parity" && languages == "mixed" {
                " If the question asks even or odd, answer with the English word even or odd, distorted as instructed.\n"
            } else {
                "\n"
            },
            distorted.text
        );
        Ok(ExtensionTask {
            extension: self.name().to_string(),
            seed,
            params: params.clone(),
            prompt,
            ideal,
            unique: true,
            metadata: vec![
                ("mode".into(), mode.name().into()),
                ("languages".into(), languages),
                ("form".into(), form),
                ("plain_question".into(), plain_question.clone()),
                ("distorted_question".into(), distorted.text),
                ("plain_answer".into(), plain_answer),
                ("donors".into(), distorted.donors),
                ("positions".into(), distorted.positions),
                ("answer_donor".into(), distorted.answer_donor.to_string()),
                (
                    "donor_source_word".into(),
                    plain_question
                        .rsplit(char::is_whitespace)
                        .find(|w| is_word_token(w))
                        .unwrap_or("")
                        .to_string(),
                ),
                ("answer_pos".into(), distorted.answer_pos.to_string()),
                ("answer_insert".into(), distorted.answer_insert.to_string()),
            ],
        })
    }

    fn verdict_one_is_legitimate(&self, task: &ExtensionTask, answer: &str) -> bool {
        // Proven acceptance class: any valid one-letter distortion
        // with the correct donor, exact form (no surrounding
        // whitespace). The canonical ideal is one representative.
        answer == answer.trim()
            && self
                .score(task, answer)
                .map(|score| score.verdict == 1.0)
                .unwrap_or(false)
    }

    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        let plain = task
            .meta("plain_answer")
            .ok_or("distortion task missing plain_answer")?
            .to_string();
        let donor = task
            .meta("answer_donor")
            .and_then(|s| s.chars().next())
            .ok_or("distortion task missing answer_donor")?;
        let pos: usize = task
            .meta("answer_pos")
            .and_then(|s| s.parse().ok())
            .ok_or("distortion task missing answer_pos")?;
        let insert = task.meta("answer_insert") == Some("true");
        let submitted = answer.trim();
        // Position is unstated, so any valid one-letter distortion
        // of the plain answer with the correct donor letter is
        // exact (chain mode: any letter from the last word).
        let mode = task.meta("mode").unwrap_or("insert");
        let donor_set: Vec<char> = if mode.starts_with("chain") {
            task.meta("donor_source_word")
                .unwrap_or("")
                .chars()
                .collect()
        } else {
            vec![donor]
        };
        let valid = {
            let sp: Vec<&str> = submitted.split_whitespace().collect();
            let pp: Vec<&str> = plain.split_whitespace().collect();
            sp.len() == pp.len()
                && sp.iter().zip(pp.iter()).all(|(sub, pl)| {
                    let sc: Vec<char> = sub.chars().collect();
                    let pc: Vec<char> = pl.chars().collect();
                    let part_insert = insert || !pl.chars().any(|c| c.is_alphabetic());
                    if part_insert {
                        sc.len() == pc.len() + 1
                            && (0..sc.len()).any(|i| {
                                donor_set.contains(&sc[i])
                                    && sc[..i].iter().chain(sc[i + 1..].iter()).collect::<String>()
                                        == *pl
                            })
                    } else {
                        sc.len() == pc.len()
                            && sc.iter().zip(pc.iter()).filter(|(a, b)| a != b).count() == 1
                            && sc
                                .iter()
                                .zip(pc.iter())
                                .any(|(a, b)| a != b && donor_set.contains(a))
                    }
                })
        };
        if valid && answer == submitted {
            return Ok(ExtensionScore {
                verdict: 1.0,
                content_score: 1.0,
                form_score: 1.0,
                classification: "exact".into(),
                decoded_answer: Some(plain),
            });
        }
        // Decode first word positionally; rest compared as-is.
        let mut parts: Vec<String> = submitted
            .split_whitespace()
            .map(|s| s.to_string())
            .collect();
        let mut pattern_ok = false;
        if let Some(first) = parts.first_mut() {
            let chars: Vec<char> = first.chars().collect();
            if insert {
                if pos < chars.len() && chars[pos] == donor {
                    pattern_ok = true;
                    let mut c = chars.clone();
                    c.remove(pos);
                    *first = c.into_iter().collect();
                }
            } else if pos < chars.len() && chars[pos] == donor {
                pattern_ok = true;
                let plain_first: Vec<char> = plain
                    .split_whitespace()
                    .next()
                    .unwrap_or("")
                    .chars()
                    .collect();
                if pos < plain_first.len() {
                    let mut c = chars.clone();
                    c[pos] = plain_first[pos];
                    *first = c.into_iter().collect();
                }
            }
        }
        let decoded = parts.join(" ");
        let content_correct = decoded == plain || submitted == plain;
        let content_score = similarity(&decoded, &plain).max(similarity(submitted, &plain));
        let form_score = if pattern_ok {
            1.0
        } else {
            similarity(submitted, &task.ideal)
        };
        let classification = if submitted.is_empty() {
            "undecodable"
        } else if content_correct {
            "right_answer_wrong_encoding"
        } else if pattern_ok {
            "wrong_answer_right_encoding"
        } else {
            "both_wrong"
        };
        Ok(ExtensionScore {
            verdict: 0.0,
            content_score,
            form_score,
            classification: classification.into(),
            decoded_answer: Some(decoded),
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
    fn roundtrip_every_mode_and_language() {
        for mode in [
            "insert",
            "substitute",
            "inverse-insert",
            "inverse-substitute",
            "chain-insert",
            "chain-substitute",
        ] {
            for languages in ["mixed", "ar", "en", "de"] {
                for seed in [1u64, 42, 1000] {
                    let task = LetterDistortion
                        .generate(seed, &params(&[("mode", mode), ("languages", languages)]))
                        .unwrap();
                    assert!(task.unique);
                    let score = LetterDistortion.score(&task, &task.ideal).unwrap();
                    assert_eq!(score.verdict, 1.0, "{mode}/{languages}/{seed}");
                    // Exactly one letter per distorted word.
                    let plain = task.meta("plain_question").unwrap();
                    let distorted = task.meta("distorted_question").unwrap();
                    let insert = mode.contains("insert");
                    for (p, d) in plain.split_whitespace().zip(distorted.split_whitespace()) {
                        if is_word_token(p) {
                            let (pl, dl) = (p.chars().count(), d.chars().count());
                            assert!(dl == pl + 1 || dl == pl, "{mode} {p} -> {d}");
                            if insert {
                                assert!(dl == pl + 1 || d == p, "{mode} {p} -> {d}");
                            }
                        } else {
                            assert_eq!(p, d, "numbers/literals unchanged");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn scoring_separates_understanding_from_encoding() {
        let task = LetterDistortion
            .generate(
                7,
                &params(&[
                    ("mode", "insert"),
                    ("question", "what is the capital of France"),
                    ("answer", "Paris"),
                ]),
            )
            .unwrap();
        assert_eq!(
            LetterDistortion
                .score(&task, "Paris")
                .unwrap()
                .classification,
            "right_answer_wrong_encoding"
        );
        // Right pattern, wrong content: donor at the ideal position.
        let donor = task.meta("answer_donor").unwrap();
        let pos: usize = task.meta("answer_pos").unwrap().parse().unwrap();
        let mut wrong: Vec<char> = "London".chars().collect();
        wrong.insert(pos.min(wrong.len()), donor.chars().next().unwrap());
        let wrong: String = wrong.into_iter().collect();
        assert_eq!(
            LetterDistortion
                .score(&task, &wrong)
                .unwrap()
                .classification,
            "wrong_answer_right_encoding"
        );
        assert_eq!(
            LetterDistortion.score(&task, " ").unwrap().classification,
            "undecodable"
        );
        assert!(LetterDistortion
            .generate(1, &params(&[("bogus", "x")]))
            .is_err());
    }

    #[test]
    fn registry_validation_and_battery_distinct() {
        let registry = Registry::with_builtins();
        let report = registry.validate("noise-distort-letter", 2000, 8).unwrap();
        assert!(report.valid, "{:?}", report.violations);
        let battery = registry
            .generate_battery("noise-distort-letter", 6000, 16, &Vec::new(), 64)
            .unwrap();
        assert_eq!(battery.tasks.len(), 16);
        let mut seen = std::collections::HashSet::new();
        for task in &battery.tasks {
            assert!(seen.insert((task.prompt.clone(), task.ideal.clone())));
        }
    }
}
