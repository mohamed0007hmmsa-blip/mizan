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
//! The plain answer is known by construction. Generation and
//! scoring share one per-part rule, so the canonical ideal is
//! always in the verdict-1 acceptance class: every
//! whitespace-separated answer part is distorted exactly once,
//! including signed/decimal numbers and punctuation-bearing
//! parts (a leading `-` never exempts a part). In substitution
//! modes a part with no alphabetic character different from the
//! donor — a number, a punctuation-only part, or a part whose
//! letters are all already the donor — gets the donor inserted
//! instead, because a substitution there would be invisible or
//! would destroy a digit/sign. That exception is stated in the
//! prompt, and the certificate checker re-verifies the whole
//! structure (question words, donors, positions, ideal) plus
//! regeneration from seed+params.

use crate::dataset::{builtin_dataset, DatasetEntry, LANGUAGES};
use crate::extension::{
    adversarial_answers, normalize_line_whitespace, param, reject_unknown_params, score_is_sane,
    ExtensionParams, ExtensionScore, ExtensionTask, TaskExtension,
};
use crate::noise::similarity;
use engine_core::pyrng::PyRandom;

/// Distortion mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    /// Donor letter from first word inserted into each later word.
    Insert,
    /// Donor letter from first word substituted into each later word.
    Substitute,
    /// Donor letter from last word inserted into each earlier word.
    InverseInsert,
    /// Donor letter from last word substituted into each earlier word.
    InverseSubstitute,
    /// Each word donates a letter inserted into the next eligible word.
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
    pub(crate) fn is_insert(self) -> bool {
        matches!(self, Mode::Insert | Mode::InverseInsert | Mode::ChainInsert)
    }
    pub(crate) fn is_chain(self) -> bool {
        matches!(self, Mode::ChainInsert | Mode::ChainSubstitute)
    }
    pub(crate) fn is_inverse(self) -> bool {
        matches!(self, Mode::InverseInsert | Mode::InverseSubstitute)
    }
    fn rule_text(self) -> &'static str {
        match self {
            Mode::Insert => "one letter was taken from the first eligible word of the question and inserted into every following eligible word (exactly one inserted letter per eligible word; ineligible tokens (numbers, punctuation-bearing tokens, and one-letter words) are unchanged; the first eligible word itself is clean)",
            Mode::Substitute => "one letter was taken from the first eligible word of the question and substituted for exactly one letter in every following eligible word (ineligible tokens (numbers, punctuation-bearing tokens, and one-letter words) are unchanged; the first eligible word itself is clean; if every letter of an eligible word is already that donor letter, the donor is inserted into that word instead so the distortion stays visible)",
            Mode::InverseInsert => "one letter was taken from the last eligible word of the question and inserted into every earlier eligible word (exactly one inserted letter per eligible word; ineligible tokens (numbers, punctuation-bearing tokens, and one-letter words) are unchanged; the last eligible word itself is clean)",
            Mode::InverseSubstitute => "one letter was taken from the last eligible word of the question and substituted for exactly one letter in every earlier eligible word (ineligible tokens (numbers, punctuation-bearing tokens, and one-letter words) are unchanged; the last eligible word itself is clean; if every letter of an eligible word is already that donor letter, the donor is inserted into that word instead so the distortion stays visible)",
            Mode::ChainInsert => "each eligible word of the question donated one of its letters, inserted into the next eligible word (exactly one inserted letter per eligible word after the first; ineligible tokens (numbers, punctuation-bearing tokens, and one-letter words) are unchanged; the first eligible word itself is clean)",
            Mode::ChainSubstitute => "each eligible word of the question donated one of its letters, substituted for exactly one letter in the next eligible word (ineligible tokens (numbers, punctuation-bearing tokens, and one-letter words) are unchanged; the first eligible word itself is clean; if every letter of an eligible word is already its donor letter, that donor is inserted into the word instead so the distortion stays visible)",
        }
    }
    fn answer_rule(self) -> &'static str {
        match self {
            Mode::Insert | Mode::InverseInsert => {
                "write your answer with that same donor letter inserted exactly once into each whitespace-separated part of it (a signed or decimal number is one part: insert the letter into that part, keeping its sign and digits)"
            }
            Mode::Substitute | Mode::InverseSubstitute => {
                "write your answer with that same donor letter substituted for exactly one letter in each whitespace-separated part of it; in a part with no letter different from the donor (a signed or decimal number, or a part whose letters are all already the donor) insert the donor into that part instead, keeping any sign and digits"
            }
            Mode::ChainInsert => {
                "write your answer with one letter taken from the last eligible word of the question inserted exactly once into each whitespace-separated part of it (a signed or decimal number is one part: insert the letter into that part, keeping its sign and digits)"
            }
            Mode::ChainSubstitute => {
                "write your answer with one letter taken from the last eligible word of the question substituted for exactly one letter in each whitespace-separated part of it; in a part with no letter different from your chosen donor (a signed or decimal number, or a part whose letters are all already that donor) insert that donor into the part instead, keeping any sign and digits"
            }
        }
    }
}

pub(crate) fn is_word_token(word: &str) -> bool {
    word.chars().count() >= 2 && word.chars().all(|c| c.is_alphabetic())
}

/// Whether distorting `part` with `donor` is an insertion.
/// This is the single rule generation, scoring, legitimacy and
/// the certificate all share. Insertion modes always insert.
/// Substitution modes insert exactly when the part has no
/// alphabetic character different from the donor: signed and
/// decimal numbers (`-8`, `3.14`), punctuation-only parts, and
/// parts whose letters are all already the donor (a one-letter
/// answer equal to the donor) cannot show a substitution
/// without destroying a digit/sign or changing nothing.
fn effective_insert(part: &str, donor: char, base_insert: bool) -> bool {
    base_insert || !part.chars().any(|c| c.is_alphabetic() && c != donor)
}

/// Distort one token/part with `donor`; returns
/// (distorted, position, effective_insert). Insertion position
/// is interior when possible; substitution picks an alphabetic
/// position whose letter differs from the donor, so the
/// distortion is exactly one visible letter and every other
/// character (sign, digits, punctuation, Arabic letters) is
/// preserved exactly, char for char, with no normalization.
fn distort_token(
    token: &str,
    donor: char,
    base_insert: bool,
    rng: &mut PyRandom,
) -> (String, usize, bool) {
    let chars: Vec<char> = token.chars().collect();
    let insert = effective_insert(token, donor, base_insert);
    if insert {
        let pos = if chars.len() >= 2 {
            1 + rng.choice_index(chars.len() - 1)
        } else {
            rng.choice_index(chars.len() + 1)
        };
        let mut out = chars.clone();
        out.insert(pos, donor);
        (out.into_iter().collect(), pos, true)
    } else {
        let candidates: Vec<usize> = (0..chars.len())
            .filter(|i| chars[*i].is_alphabetic() && chars[*i] != donor)
            .collect();
        debug_assert!(!candidates.is_empty());
        let pos = candidates[rng.choice_index(candidates.len())];
        let mut out = chars.clone();
        out[pos] = donor;
        (out.into_iter().collect(), pos, false)
    }
}

/// Is `submitted` a valid one-letter distortion of the plain
/// part, with a donor from `donor_set`, under the shared rule?
/// Any position is accepted (positions are unstated); in chain
/// modes any donor letter from the source word is accepted,
/// including the choice-dependent insertion fallback above.
pub(crate) fn valid_distorted_part(
    plain: &str,
    submitted: &str,
    base_insert: bool,
    donor_set: &[char],
) -> bool {
    let sc: Vec<char> = submitted.chars().collect();
    let pc: Vec<char> = plain.chars().collect();
    // Insertion: removing the donor at some position restores
    // the plain part exactly. In substitution modes this is
    // legitimate only for a donor the part could not show as a
    // substitution (see `effective_insert`).
    if sc.len() == pc.len() + 1 {
        return (0..sc.len()).any(|i| {
            donor_set.contains(&sc[i])
                && effective_insert(plain, sc[i], base_insert)
                && sc[..i]
                    .iter()
                    .chain(sc[i + 1..].iter())
                    .copied()
                    .collect::<String>()
                    == plain
        });
    }
    // Substitution: exactly one differing position, the plain
    // character there is a letter, the submitted one is a donor.
    !base_insert && sc.len() == pc.len() && {
        let diffs: Vec<usize> = (0..sc.len()).filter(|i| sc[*i] != pc[*i]).collect();
        diffs.len() == 1 && pc[diffs[0]].is_alphabetic() && donor_set.contains(&sc[diffs[0]])
    }
}

/// Is `submitted` a valid distorted answer for `plain`? Every
/// whitespace-separated part is distorted exactly once, parts
/// are joined by exactly one space, and there is no leading or
/// trailing whitespace (exact form; a widened/tabbed separator
/// is a form defect, not a legitimate acceptance).
fn valid_distorted_answer(
    plain: &str,
    submitted: &str,
    base_insert: bool,
    donor_set: &[char],
) -> bool {
    if submitted.is_empty() || submitted != submitted.trim() {
        return false;
    }
    let plain_parts: Vec<&str> = plain.split_whitespace().collect();
    let submitted_parts: Vec<&str> = submitted.split(' ').collect();
    !plain_parts.is_empty()
        && submitted_parts.len() == plain_parts.len()
        && submitted_parts
            .iter()
            .zip(plain_parts.iter())
            .all(|(sub, pl)| valid_distorted_part(pl, sub, base_insert, donor_set))
}

/// Recover the distortion mode from the prompt's stated rule
/// alone (prompt-only; no metadata, seed or ideal). The rule
/// sentences are the generator's own `rule_text` phrases, so
/// a prompt that does not state one of them is unparseable
/// for the gate and fails closed there.
pub(crate) fn mode_from_prompt(prompt: &str) -> Option<Mode> {
    if prompt.contains("each eligible word of the question donated") {
        if prompt.contains("inserted into the next eligible word") {
            Some(Mode::ChainInsert)
        } else if prompt.contains("substituted for exactly one letter in the next eligible word") {
            Some(Mode::ChainSubstitute)
        } else {
            None
        }
    } else if prompt.contains("taken from the last eligible word of the question") {
        if prompt.contains("and inserted into every earlier eligible word") {
            Some(Mode::InverseInsert)
        } else if prompt.contains("and substituted for exactly one letter in every earlier") {
            Some(Mode::InverseSubstitute)
        } else {
            None
        }
    } else if prompt.contains("taken from the first eligible word of the question") {
        if prompt.contains("and inserted into every following eligible word") {
            Some(Mode::Insert)
        } else if prompt.contains("and substituted for exactly one letter in every following") {
            Some(Mode::Substitute)
        } else {
            None
        }
    } else {
        None
    }
}

/// The distorted question line: the prompt's last line, after
/// the stated rules. `None` when the prompt has no such line
/// separate from the rules (gate fails closed on that).
pub(crate) fn distorted_question_line(prompt: &str) -> Option<&str> {
    let (_, last) = prompt.rsplit_once('\n')?;
    let last = last.trim();
    if last.is_empty() || last.contains("eligible word") || last.split_whitespace().count() < 2 {
        None
    } else {
        Some(last)
    }
}

/// Deterministically distort a plain answer with `donor`
/// under the shared per-part rule (any valid position; the
/// scorer's acceptance class is position-free). Used by the
/// gate's memorized-template baseline to write its recovered
/// plain answer in distorted form.
pub(crate) fn distort_answer_with_donor(plain: &str, donor: char, base_insert: bool) -> String {
    plain
        .split_whitespace()
        .map(|part| {
            let chars: Vec<char> = part.chars().collect();
            if effective_insert(part, donor, base_insert) {
                let pos = usize::min(1, chars.len());
                let mut out = chars.clone();
                out.insert(pos, donor);
                out.into_iter().collect::<String>()
            } else {
                let pos = chars
                    .iter()
                    .position(|c| c.is_alphabetic() && *c != donor)
                    .unwrap_or(0);
                let mut out = chars.clone();
                if out.is_empty() {
                    out.push(donor);
                } else {
                    out[pos] = donor;
                }
                out.into_iter().collect::<String>()
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// Plain-part candidates that could distort to BOTH
/// `ideal_part` (donor `donor_ideal`) and `answer_part`
/// (donor `donor_answer`) under the scorer's per-part rule
/// (`valid_distorted_part`). Complete case split on how the
/// two forms relate to the one plain part:
///
/// - a form one character longer than the plain part is an
///   insertion (insert modes always; substitution modes only
///   via the `effective_insert` fallback), so removing a
///   donor occurrence from it restores the plain part;
/// - a form the same length as the plain part (substitution
///   modes only) differs from it at exactly one position,
///   where the form shows its donor and the plain part shows
///   an alphabetic character. If the two forms distort
///   different positions, the plain character at each
///   position is the other form's character there. If they
///   distort the SAME position — chain-substitute with two
///   different donors from the last word, or identical forms
///   — the plain character there is a third letter destroyed
///   in both forms and present in neither (HOLE-A1,
///   2026-12-28: plain `fpoK`, ideal `opoK`, memorizer
///   `KpoK`); any representative alphabetic character
///   different from both donors witnesses that reading,
///   because `valid_distorted_part` constrains that position
///   only to be alphabetic and different from the donor.
///
/// Every candidate is re-checked with `valid_distorted_part`
/// itself in `distorted_part_equivalent`, so a candidate
/// that merely looks plausible never decides the gate.
fn plain_part_candidates(
    ideal_part: &str,
    answer_part: &str,
    donor_ideal: char,
    donor_answer: char,
    base_insert: bool,
) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut push = |candidate: String| {
        if !candidate.is_empty() && !out.contains(&candidate) {
            out.push(candidate);
        }
    };
    let ideal_chars: Vec<char> = ideal_part.chars().collect();
    let answer_chars: Vec<char> = answer_part.chars().collect();
    for (form, other, donor) in [
        (&ideal_chars, &answer_chars, donor_ideal),
        (&answer_chars, &ideal_chars, donor_answer),
    ] {
        for (pos, ch) in form.iter().enumerate() {
            if *ch != donor {
                continue;
            }
            // Insertion: removing the donor restores the plain.
            push(
                form[..pos]
                    .iter()
                    .chain(form[pos + 1..].iter())
                    .collect::<String>(),
            );
            // Substitution at a different position than the
            // other form: the plain character here is the
            // other form's character at this position.
            if !base_insert && other.len() == form.len() && other[pos] != donor {
                let mut candidate = form.clone();
                candidate[pos] = other[pos];
                push(candidate.into_iter().collect());
            }
        }
    }
    // Substitution at the same position in both forms (or
    // identical forms): the forms agree everywhere except
    // possibly that position, where each shows its own
    // donor, and the plain character is a third destroyed
    // letter. One representative witness is enough (see the
    // case split above).
    if !base_insert && ideal_chars.len() == answer_chars.len() {
        let diffs: Vec<usize> = (0..ideal_chars.len())
            .filter(|pos| ideal_chars[*pos] != answer_chars[*pos])
            .collect();
        if diffs.len() <= 1 {
            let positions: Vec<usize> = if diffs.len() == 1 {
                diffs
            } else {
                (0..ideal_chars.len()).collect()
            };
            for pos in positions {
                if ideal_chars[pos] == donor_ideal && answer_chars[pos] == donor_answer {
                    if let Some(witness) = ['a', 'b', 'c', 'd']
                        .into_iter()
                        .find(|c| *c != donor_ideal && *c != donor_answer)
                    {
                        let mut candidate = ideal_chars.clone();
                        candidate[pos] = witness;
                        push(candidate.into_iter().collect());
                    }
                }
            }
        }
    }
    out
}

/// Is there one plain part that both forms are valid
/// distortions of, under exactly the scorer's per-part rule
/// (`valid_distorted_part`, the rule `score` reaches through
/// `valid_distorted_answer`)? Form lengths can differ by at
/// most one (each form is the plain part or the plain part
/// plus an inserted donor); anything wider is not equivalent.
fn distorted_part_equivalent(
    ideal_part: &str,
    answer_part: &str,
    donor_ideal: char,
    donor_answer: char,
    base_insert: bool,
) -> bool {
    let ideal_len = ideal_part.chars().count();
    let answer_len = answer_part.chars().count();
    if ideal_len.abs_diff(answer_len) > 1 {
        return false;
    }
    plain_part_candidates(
        ideal_part,
        answer_part,
        donor_ideal,
        donor_answer,
        base_insert,
    )
    .iter()
    .any(|plain| {
        valid_distorted_part(plain, ideal_part, base_insert, &[donor_ideal])
            && valid_distorted_part(plain, answer_part, base_insert, &[donor_answer])
    })
}

/// Is `answer` in the same verdict-1 acceptance class as
/// `ideal` for a distortion prompt? This is the gate's
/// decision for the memorized-template baseline, judged by
/// the scorer's own equivalence (`valid_distorted_answer`,
/// the shared per-part rule `score` uses), NOT by text
/// equality with the ideal: a baseline answer distorted at
/// a different valid donor position than the canonical
/// ideal is still a solve and must refuse issuance.
///
/// The check reads only the prompt (stated mode + the
/// question line, which bounds the donor), the ideal, and
/// the candidate answer. It never reads task metadata or
/// seed, so misleading metadata cannot change the gate
/// decision (control A-CTRL-04). Donor bounds follow the
/// scorer's `donor_set` per mode, as far as the prompt
/// states them: non-chain modes have one donor letter from
/// the clean anchor word (first eligible word, last for
/// inverse modes), the same donor in every part for both
/// forms; chain modes accept any donor letter of the plain
/// last eligible word in each part independently — for
/// chain-insert that word's letters are a subset of the
/// distorted last word in the prompt, and for
/// chain-substitute its destroyed letter can be any
/// alphabetic character, so the donor is bounded only to
/// letters actually shown in each form. The one coupling
/// not reconstructed is that chain donors must all come
/// from that single last word; ignoring it can only refuse
/// conservatively on an alternate common plain reading,
/// never admit a solve.
///
/// Soundness direction: if the scorer gives `answer`
/// verdict 1, both forms are valid distortions of the one
/// plain answer under allowed donors, the per-part case
/// split in `plain_part_candidates` enumerates that plain
/// part (including the third destroyed letter when both
/// forms substitute the same position with different
/// donors), and this returns true — no verdict-1 baseline
/// answer is admitted, in any mode and with any number of
/// answer parts. The converse can refuse conservatively
/// when two forms share an alternate common plain reading;
/// that only refuses issuance, never admits a solve.
pub(crate) fn distortion_answer_equivalent(prompt: &str, ideal: &str, answer: &str) -> bool {
    if answer == ideal {
        return true;
    }
    if answer.is_empty() || answer != answer.trim() {
        return false;
    }
    let Some(mode) = mode_from_prompt(prompt) else {
        return false;
    };
    let Some(question) = distorted_question_line(prompt) else {
        return false;
    };
    let eligible: Vec<&str> = question
        .split_whitespace()
        .filter(|w| is_word_token(w))
        .collect();
    if eligible.len() < 2 {
        return false;
    }
    // Scorer form: parts joined by exactly one space, part
    // count equal to the plain answer's — hence equal to the
    // ideal's. No part-count bound: parts are independent
    // given the donor rule, so there is no product to cap.
    let ideal_parts: Vec<&str> = ideal.split(' ').collect();
    let answer_parts: Vec<&str> = answer.split(' ').collect();
    if ideal_parts.len() != answer_parts.len() {
        return false;
    }
    let distinct_alpha = |text: &str| -> Vec<char> {
        let mut out: Vec<char> = Vec::new();
        for ch in text.chars() {
            if ch.is_alphabetic() && !out.contains(&ch) {
                out.push(ch);
            }
        }
        out
    };
    if mode.is_chain() {
        // Chain-insert donors must be letters of the plain
        // last eligible word, hence of its distorted form in
        // the prompt; chain-substitute donors are unbounded
        // beyond the letters each form shows (destroyed
        // letter). Per part, each form's donor is a letter
        // that form actually shows.
        let last_word_letters = if mode.is_insert() {
            distinct_alpha(eligible[eligible.len() - 1])
        } else {
            Vec::new()
        };
        ideal_parts
            .iter()
            .zip(answer_parts.iter())
            .all(|(ideal_part, answer_part)| {
                distinct_alpha(ideal_part).into_iter().any(|donor_ideal| {
                    (last_word_letters.is_empty() || last_word_letters.contains(&donor_ideal))
                        && distinct_alpha(answer_part).into_iter().any(|donor_answer| {
                            (last_word_letters.is_empty()
                                || last_word_letters.contains(&donor_answer))
                                && distorted_part_equivalent(
                                    ideal_part,
                                    answer_part,
                                    donor_ideal,
                                    donor_answer,
                                    mode.is_insert(),
                                )
                        })
                })
            })
    } else {
        // One donor from the clean anchor word, same donor
        // every part, both forms (scorer `donor_set` is a
        // singleton outside chain modes).
        let anchor = if mode.is_inverse() {
            eligible[eligible.len() - 1]
        } else {
            eligible[0]
        };
        distinct_alpha(anchor).into_iter().any(|donor| {
            ideal_parts
                .iter()
                .zip(answer_parts.iter())
                .all(|(ideal_part, answer_part)| {
                    distorted_part_equivalent(
                        ideal_part,
                        answer_part,
                        donor,
                        donor,
                        mode.is_insert(),
                    )
                })
        })
    }
}

/// Scorer verdict-1 test for one answer (the measurement
/// judge; the gate decision above is its metadata-free
/// equivalence form).
#[cfg(test)]
pub(crate) fn distortion_verdict_one(task: &ExtensionTask, answer: &str) -> bool {
    LetterDistortion
        .score(task, answer)
        .map(|score| score.verdict == 1.0)
        .unwrap_or(false)
}

struct Distorted {
    text: String,
    /// Donor letter applied to the answer.
    answer_donor: char,
    answer_pos: usize,
    /// Effective insertion for the first answer part (the
    /// canonical ideal's first distortion; see
    /// `effective_insert`).
    answer_insert: bool,
    /// Word the answer donor was taken from (anchor word, or
    /// the last word in chain modes).
    donor_source_word: String,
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
        let (distorted, pos, _) = distort_token(words[i], donor, mode.is_insert(), &mut rng);
        out[i] = distorted;
        donors.push(donor.to_string());
        positions.push(pos.to_string());
        prev_word = Some(i);
    }
    // Answer distortion: donor per mode, and *every*
    // whitespace-separated part is distorted exactly once under
    // the shared `effective_insert` rule — signed/decimal
    // numbers and punctuation-bearing parts included. (The old
    // alphanumeric-only gate left `-8` undistorted while the
    // scorer required a distortion, so the ideal itself scored
    // verdict 0 on every seed whose answer was negative.)
    let donor_source_word = match mode {
        Mode::ChainInsert | Mode::ChainSubstitute => words[*word_idx.last().unwrap()],
        _ => words[anchor],
    }
    .to_string();
    let answer_donor = match mode {
        Mode::ChainInsert | Mode::ChainSubstitute => {
            pick_letter(&mut rng, words[*word_idx.last().unwrap()])
        }
        _ => anchor_donor,
    };
    let mut ideal_parts = Vec::new();
    let mut answer_pos = 0usize;
    let mut answer_insert = mode.is_insert();
    for (j, part) in plain_answer.split_whitespace().enumerate() {
        let (d, pos, insert) = distort_token(part, answer_donor, mode.is_insert(), &mut rng);
        if j == 0 {
            answer_pos = pos;
            answer_insert = insert;
        }
        ideal_parts.push(d);
    }
    if ideal_parts.is_empty() {
        return Err("distortion answer must be non-empty".into());
    }
    Ok((
        Distorted {
            text: out.join(" "),
            answer_donor,
            answer_pos,
            answer_insert,
            donor_source_word,
            donors: donors.join(","),
            positions: positions.join(","),
        },
        ideal_parts.join(" "),
    ))
}

/// Scoring context parsed from task metadata: the plain
/// answer, mode, canonical donor/position, and the legitimate
/// donor set (the one donor, or every letter of the last word
/// in chain modes).
struct AnswerRule {
    mode: Mode,
    plain: String,
    donor: char,
    donor_set: Vec<char>,
    pos: usize,
}

fn answer_rule(task: &ExtensionTask) -> Result<AnswerRule, String> {
    let plain = task
        .meta("plain_answer")
        .ok_or("distortion task missing plain_answer")?
        .to_string();
    let donor_text = task
        .meta("answer_donor")
        .ok_or("distortion task missing answer_donor")?;
    let mut donor_chars = donor_text.chars();
    let donor = donor_chars
        .next()
        .ok_or("distortion task missing answer_donor")?;
    if donor_chars.next().is_some() {
        return Err("distortion answer_donor must be exactly one character".into());
    }
    let pos: usize = task
        .meta("answer_pos")
        .and_then(|s| s.parse().ok())
        .ok_or("distortion task missing answer_pos")?;
    let mode = Mode::parse(task.meta("mode").unwrap_or("insert"))?;
    let donor_set: Vec<char> = if matches!(mode, Mode::ChainInsert | Mode::ChainSubstitute) {
        let set: Vec<char> = task
            .meta("donor_source_word")
            .unwrap_or("")
            .chars()
            .filter(|c| c.is_alphabetic())
            .collect();
        if set.is_empty() {
            vec![donor]
        } else {
            set
        }
    } else {
        vec![donor]
    };
    Ok(AnswerRule {
        mode,
        plain,
        donor,
        donor_set,
        pos,
    })
}

/// Worked example for the prompt, chosen so it never leaks
/// this task's question (see audit note inside).
fn worked_example(
    insert: bool,
    plain_question: &str,
    distorted_question: &str,
) -> Result<&'static str, String> {
    // Audit 2026-12-21: both primary worked examples are
    // themselves dataset entries ("Which larger 31 or 13",
    // comparison; "What half 14", half), so a seed landing
    // on that entry printed the task's clean question, its
    // distorted form and its answer inside the prompt
    // (ladder seed 93100; the half case is below the
    // admission gate's 16-char metadata threshold and
    // passed). Keep the primary example byte-identical for
    // every non-colliding task (fixed ruler / regeneration),
    // switch to a non-dataset alternate exactly when the
    // example would contain this task's plain or distorted
    // question (whitespace-insensitive, any length), and
    // refuse loudly if a custom question collides with
    // both. The admission gate is not weakened.
    let strip = |s: &str| s.chars().filter(|c| !c.is_whitespace()).collect::<String>();
    let (plain_stripped, distorted_stripped) = (strip(plain_question), strip(distorted_question));
    // (example text, its clean question, its distorted form)
    let candidates: [(&str, &str, &str); 2] = if insert {
        [
            (
                "Worked example (insertion): the clean question \"Which larger 31 or 13\" with donor letter i taken from \"Which\" becomes \"Which liarger 31 oir 13\" — i inserted into larger and into or; the answer 31 is written with i inserted: 3i1.",
                "Which larger 31 or 13",
                "Which liarger 31 oir 13",
            ),
            (
                "Worked example (insertion): the clean question \"Which ocean is larger Pacific or Atlantic\" with donor letter i taken from \"Which\" becomes \"Which oicean iis liarger Piacific oir Aitlantic\" — i inserted into every following word; the answer Pacific is written with i inserted: Piacific.",
                "Which ocean is larger Pacific or Atlantic",
                "Which oicean iis liarger Piacific oir Aitlantic",
            ),
        ]
    } else {
        [
            (
                "Worked example (substitution): the clean question \"What half 14\" with donor letter t taken from \"What\" becomes \"What talf 14\" — t substituted for h in half; the answer 7 is written with t inserted among its digits: 7t.",
                "What half 14",
                "What talf 14",
            ),
            (
                "Worked example (substitution): the clean question \"What color is ripe banana\" with donor letter t taken from \"What\" becomes \"What tolor ts tipe tanana\" — t substituted for one letter in every following word; the answer yellow is written with t substituted for its first letter: tellow.",
                "What color is ripe banana",
                "What tolor ts tipe tanana",
            ),
        ]
    };
    let example = candidates
        .into_iter()
        .find(|(text, clean, distorted_example)| {
            let text = strip(text);
            !text.contains(&plain_stripped)
                && !text.contains(&distorted_stripped)
                && !plain_stripped.contains(&strip(clean))
                && !distorted_stripped.contains(&strip(distorted_example))
        })
        .map(|(text, _, _)| text)
        .ok_or("worked example would leak the plain question; refusing to issue this task")?;
    Ok(example)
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
        "donor letter and positions are seed-derived and engine-known; insertion decoding removes the character at the known position (round-trip exact, injective given position+letter) and substitution replaces the known position, exactly one letter per word (lean/LetterDistortion.lean); the plain answer is known by construction and unique, and verdict 1 accepts exactly its valid one-letter distortions under the shared per-part rule (every whitespace-separated part distorted once, signed/decimal parts included; substitution modes insert the donor into a part with no letter different from it; any position, since position is unstated; chain modes any donor letter from the last word; exact single-space form) — the ideal is the canonical representative, and verify_certificate re-checks the question/answer distortion structure, the ideal's membership in that class, adversarial mutations, and regeneration from seed+params"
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
        let (mut plain_question, plain_answer, form) =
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
        if form == "parity" && matches!(languages.as_str(), "ar" | "de") {
            plain_question = plain_question
                .replace(" (answer in English: even or odd)", "")
                .trim()
                .to_string();
        }
        if plain_question.trim().is_empty() || plain_answer.trim().is_empty() {
            return Err("distortion question and answer must be non-empty".into());
        }
        let (distorted, ideal) = distort_sentence(&plain_question, &plain_answer, mode, seed)?;
        let example = worked_example(mode.is_insert(), &plain_question, &distorted.text)?;
        let prompt = format!(
            "The following question has exactly one letter distorted in every eligible word (a word of at least two letters, all alphabetic; numbers, punctuation-bearing tokens, and one-letter words are unchanged): {}. The mechanism is exactly this and nothing else; only the donor letter and the distorted positions are unstated, and both are recoverable from the sentence context because exactly one letter per eligible word is foreign and the intended words must make a meaningful question (languages may mix word by word). {} Answer the question, then {}. Any position for the distorted letter in your answer is accepted; join answer parts with exactly one space. Write only the distorted answer, with no explanation.{}{}",
            mode.rule_text(),
            example,
            mode.answer_rule(),
            match (form.as_str(), languages.as_str()) {
                ("parity", "mixed" | "en") => {
                    " If the question asks even or odd, answer with the English word even or odd, distorted as instructed.\n"
                }
                ("parity", "ar") => {
                    " If the question asks even or odd, answer with the Arabic word زوجي or فردي, distorted as instructed.\n"
                }
                ("parity", "de") => {
                    " If the question asks even or odd, answer with the German word gerade or ungerade, distorted as instructed.\n"
                }
                _ => "\n",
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
                ("donor_source_word".into(), distorted.donor_source_word),
                ("answer_pos".into(), distorted.answer_pos.to_string()),
                ("answer_insert".into(), distorted.answer_insert.to_string()),
            ],
        })
    }

    fn verdict_one_is_legitimate(&self, task: &ExtensionTask, answer: &str) -> bool {
        // Proven acceptance class, checked structurally (not by
        // trusting `score`): exactly the valid one-letter
        // distortions of the unique plain answer under the
        // shared per-part rule, exact form. The canonical ideal
        // is one representative.
        // Declared line-whitespace equivalence applies on top
        // of the distortion class (2026-12-21).
        answer_rule(task)
            .map(|rule| {
                valid_distorted_answer(
                    &rule.plain,
                    &normalize_line_whitespace(answer),
                    rule.mode.is_insert(),
                    &rule.donor_set,
                )
            })
            .unwrap_or(false)
    }

    /// Independent certificate check: re-verify the distortion
    /// structure from metadata (every non-anchor question word
    /// distorted exactly once with its recorded donor/position
    /// from the stated source, numbers/literals unchanged, the
    /// ideal a valid distortion of the plain answer at the
    /// recorded canonical position), probe adversarial answers,
    /// and require regeneration from seed+params to reproduce
    /// the task exactly. A tampered or merely claimed
    /// certificate verifies as `false`.
    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        if !task.unique
            || task.extension != self.name()
            || task.prompt.is_empty()
            || task.ideal.is_empty()
            || task.prompt == task.ideal
            || self.uniqueness_obligation().trim().is_empty()
        {
            return Ok(false);
        }
        let Ok(rule) = answer_rule(task) else {
            return Ok(false);
        };
        let (
            Some(plain_question),
            Some(distorted_question),
            Some(donors_text),
            Some(positions_text),
            Some(source_word),
            Some(answer_insert_text),
        ) = (
            task.meta("plain_question"),
            task.meta("distorted_question"),
            task.meta("donors"),
            task.meta("positions"),
            task.meta("donor_source_word"),
            task.meta("answer_insert"),
        )
        else {
            return Ok(false);
        };
        if task.meta("mode").is_none()
            || task.meta("languages").is_none()
            || task.meta("form").is_none()
            || !task.prompt.ends_with(distorted_question)
        {
            return Ok(false);
        }
        // Question structure.
        let plain_words: Vec<&str> = plain_question.split_whitespace().collect();
        let distorted_words: Vec<&str> = distorted_question.split_whitespace().collect();
        let word_idx: Vec<usize> = plain_words
            .iter()
            .enumerate()
            .filter(|(_, w)| is_word_token(w))
            .map(|(i, _)| i)
            .collect();
        if plain_words.len() != distorted_words.len() || word_idx.len() < 2 {
            return Ok(false);
        }
        let chain = matches!(rule.mode, Mode::ChainInsert | Mode::ChainSubstitute);
        let anchor = match rule.mode {
            Mode::InverseInsert | Mode::InverseSubstitute => *word_idx.last().unwrap(),
            _ => word_idx[0],
        };
        let expected_source = if chain {
            plain_words[*word_idx.last().unwrap()]
        } else {
            plain_words[anchor]
        };
        if source_word != expected_source || !expected_source.chars().any(|c| c == rule.donor) {
            return Ok(false);
        }
        let distorted_idx: Vec<usize> = word_idx
            .iter()
            .copied()
            .filter(|i| {
                if chain {
                    *i != word_idx[0]
                } else {
                    *i != anchor
                }
            })
            .collect();
        let donors: Vec<&str> = if donors_text.is_empty() {
            Vec::new()
        } else {
            donors_text.split(',').collect()
        };
        let positions: Vec<&str> = if positions_text.is_empty() {
            Vec::new()
        } else {
            positions_text.split(',').collect()
        };
        if donors.len() != distorted_idx.len() || positions.len() != distorted_idx.len() {
            return Ok(false);
        }
        for (k, &i) in distorted_idx.iter().enumerate() {
            let mut donor_chars = donors[k].chars();
            let Some(donor) = donor_chars.next() else {
                return Ok(false);
            };
            if donor_chars.next().is_some() {
                return Ok(false);
            }
            // Donor provenance: the anchor letter, or a letter
            // of the previous word in chain modes.
            let provenance_ok = if chain {
                let prev = word_idx[word_idx.iter().position(|j| *j == i).unwrap() - 1];
                plain_words[prev].chars().any(|c| c == donor)
            } else {
                donor == rule.donor
            };
            let Ok(pos) = positions[k].parse::<usize>() else {
                return Ok(false);
            };
            if !provenance_ok
                || !valid_distorted_part(
                    plain_words[i],
                    distorted_words[i],
                    rule.mode.is_insert(),
                    &[donor],
                )
            {
                return Ok(false);
            }
            // The recorded position is where the distortion is:
            // removing/replacing it restores the plain word.
            let dc: Vec<char> = distorted_words[i].chars().collect();
            let pc: Vec<char> = plain_words[i].chars().collect();
            let at_pos_ok = pos < dc.len()
                && dc[pos] == donor
                && if effective_insert(plain_words[i], donor, rule.mode.is_insert()) {
                    dc.len() == pc.len() + 1
                        && dc[..pos]
                            .iter()
                            .chain(dc[pos + 1..].iter())
                            .copied()
                            .collect::<String>()
                            == plain_words[i]
                } else {
                    dc.len() == pc.len()
                        && dc
                            .iter()
                            .zip(pc.iter())
                            .enumerate()
                            .all(|(j, (a, b))| j == pos || a == b)
                        && pc[pos] != donor
                };
            if !at_pos_ok {
                return Ok(false);
            }
        }
        // Everything not distorted is unchanged (anchor/first
        // word, numbers, literals).
        for (i, (p, d)) in plain_words.iter().zip(distorted_words.iter()).enumerate() {
            if !distorted_idx.contains(&i) && p != d {
                return Ok(false);
            }
        }
        // Ideal structure: a valid distortion of the plain
        // answer, with the recorded canonical first-part
        // position/effective-insert metadata telling the truth.
        if !valid_distorted_answer(
            &rule.plain,
            &task.ideal,
            rule.mode.is_insert(),
            &rule.donor_set,
        ) || !self.verdict_one_is_legitimate(task, &task.ideal)
        {
            return Ok(false);
        }
        let plain_first = rule.plain.split_whitespace().next().unwrap_or("");
        let ideal_first = task.ideal.split(' ').next().unwrap_or("");
        let first_insert = effective_insert(plain_first, rule.donor, rule.mode.is_insert());
        if answer_insert_text != first_insert.to_string() {
            return Ok(false);
        }
        let ic: Vec<char> = ideal_first.chars().collect();
        let pc: Vec<char> = plain_first.chars().collect();
        let canonical_ok = rule.pos < ic.len()
            && ic[rule.pos] == rule.donor
            && if first_insert {
                ic.len() == pc.len() + 1
                    && ic[..rule.pos]
                        .iter()
                        .chain(ic[rule.pos + 1..].iter())
                        .copied()
                        .collect::<String>()
                        == plain_first
            } else {
                ic.len() == pc.len()
                    && ic
                        .iter()
                        .zip(pc.iter())
                        .enumerate()
                        .all(|(j, (a, b))| j == rule.pos || a == b)
                    && pc[rule.pos] != rule.donor
            };
        if !canonical_ok {
            return Ok(false);
        }
        // Scoring surface: ideal exactly 1/1/1, and no
        // adversarial answer reaches verdict 1 outside the
        // structural acceptance class.
        let ideal_score = self.score(task, &task.ideal)?;
        if ideal_score.verdict != 1.0
            || ideal_score.content_score != 1.0
            || ideal_score.form_score != 1.0
            || !score_is_sane(&ideal_score)
        {
            return Ok(false);
        }
        for probe in adversarial_answers(task) {
            let score = self.score(task, &probe)?;
            if !score_is_sane(&score)
                || (score.verdict == 1.0 && !self.verdict_one_is_legitimate(task, &probe))
            {
                return Ok(false);
            }
        }
        // Regeneration from seed+params reproduces the task.
        match self.generate(task.seed, &task.params) {
            Ok(regenerated) => Ok(regenerated == crate::fairness::raw_task(task)),
            Err(_) => Ok(false),
        }
    }

    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        let rule = answer_rule(task)?;
        let plain = rule.plain;
        let plain_canonical = plain.split_whitespace().collect::<Vec<_>>().join(" ");
        let submitted = answer.trim();
        // Position is unstated, so any valid one-letter
        // distortion of the plain answer under the shared
        // per-part rule is exact (chain modes: any donor letter
        // from the last word). Generation builds the ideal with
        // the same rule, so the ideal always lands here.
        let valid = answer == submitted
            && valid_distorted_answer(&plain, submitted, rule.mode.is_insert(), &rule.donor_set);
        if valid {
            return Ok(ExtensionScore {
                verdict: 1.0,
                content_score: 1.0,
                form_score: 1.0,
                classification: "exact".into(),
                decoded_answer: Some(plain),
            });
        }
        // Diagnostics: decode the first part at the canonical
        // position; the rest is compared as-is. Exact form
        // (no surrounding whitespace, single-space separators)
        // is part of the encoding, so a whitespace defect is
        // never a perfect form score.
        let exact_form = answer == submitted
            && submitted == submitted.split_whitespace().collect::<Vec<_>>().join(" ");
        let mut parts: Vec<String> = submitted
            .split_whitespace()
            .map(|s| s.to_string())
            .collect();
        let plain_first = plain.split_whitespace().next().unwrap_or("");
        let first_insert = effective_insert(plain_first, rule.donor, rule.mode.is_insert());
        // Audit 2026-12-20: the pattern check used to look at
        // the first part only, so an extra/duplicated section
        // or unknown ink glued to the answer kept form at 1.0.
        // Perfect pattern form now also requires the plain
        // answer's part count and no unknown ink (a character
        // that is not alphanumeric, whitespace, a donor, or a
        // character of the plain answer, e.g. `€`).
        let plain_part_count = plain.split_whitespace().count();
        let part_count = parts.len();
        let known_ink = submitted.chars().all(|c| {
            c.is_alphanumeric()
                || c.is_whitespace()
                || rule.donor_set.contains(&c)
                || plain.contains(c)
        });
        let mut pattern_ok = false;
        if let Some(first) = parts.first_mut() {
            let chars: Vec<char> = first.chars().collect();
            if rule.pos < chars.len() && rule.donor_set.contains(&chars[rule.pos]) {
                pattern_ok = exact_form && part_count == plain_part_count && known_ink;
                let mut c = chars.clone();
                if first_insert {
                    c.remove(rule.pos);
                } else {
                    let plain_chars: Vec<char> = plain_first.chars().collect();
                    if rule.pos < plain_chars.len() {
                        c[rule.pos] = plain_chars[rule.pos];
                    }
                }
                *first = c.into_iter().collect();
            }
        }
        let decoded = parts.join(" ");
        let content_correct = decoded == plain_canonical || submitted == plain_canonical;
        let content_score =
            similarity(&decoded, &plain_canonical).max(similarity(submitted, &plain_canonical));
        // Whitespace padding around the ideal (similarity 1.0
        // on the trimmed text) caps form at 0.99, never 1.0;
        // a verdict-0 answer never reads content+form both 1.
        let mut form_score = if pattern_ok {
            1.0
        } else {
            similarity(submitted, &task.ideal)
        };
        if answer != submitted || (content_score == 1.0 && form_score == 1.0) {
            form_score = form_score.min(0.99);
        }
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
                for seed in (1..=50u64).chain([1000]) {
                    let task = LetterDistortion
                        .generate(seed, &params(&[("mode", mode), ("languages", languages)]))
                        .unwrap();
                    assert!(task.unique);
                    let score = LetterDistortion.score(&task, &task.ideal).unwrap();
                    assert_eq!(score.verdict, 1.0, "{mode}/{languages}/{seed}: {task:?}");
                    assert_eq!(score.content_score, 1.0, "{mode}/{languages}/{seed}");
                    assert_eq!(score.form_score, 1.0, "{mode}/{languages}/{seed}");
                    assert!(
                        LetterDistortion.verdict_one_is_legitimate(&task, &task.ideal),
                        "{mode}/{languages}/{seed}"
                    );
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
    fn parity_arabic_prompt_matches_arabic_ideal() {
        let task = LetterDistortion
            .generate(
                0,
                &params(&[("form", "parity"), ("languages", "ar"), ("mode", "insert")]),
            )
            .unwrap();
        assert_eq!(task.meta("plain_question"), Some("هل 3 زوجي أم فردي"));
        assert_eq!(task.meta("plain_answer"), Some("فردي"));
        assert!(!task.prompt.contains("answer in English"));
        assert!(task.prompt.contains("Arabic word زوجي or فردي"));
        assert!(task.prompt.contains("eligible word"));
        assert_eq!(
            LetterDistortion.score(&task, &task.ideal).unwrap().verdict,
            1.0
        );
    }

    #[test]
    fn certified_gate_ideal_and_certificate_seeds_1_to_50() {
        // Regression: seeds 3, 5, 7, 9 are subtraction entries
        // with negative plain answers (-8, -17, -26, -35); the
        // ideal used to be left undistorted and scored verdict
        // 0, so the certified gate refused those seeds while
        // even (addition) seeds passed. Honest generation /
        // certificate / scoring is checked directly here;
        // registry issuance of these dataset tasks is now
        // refused by the memorized-template gate (Track A
        // 2026-12-28), asserted below on sample seeds.
        let registry = Registry::with_builtins();
        for seed in 1..=50u64 {
            let task = LetterDistortion.generate(seed, &Vec::new()).unwrap();
            assert!(task.unique, "seed {seed}");
            assert!(
                LetterDistortion.verify_certificate(&task).unwrap(),
                "seed {seed}: certificate invalid"
            );
            let score = LetterDistortion.score(&task, &task.ideal).unwrap();
            assert_eq!(score.verdict, 1.0, "seed {seed}: ideal {task:?}");
            assert_eq!(score.content_score, 1.0, "seed {seed}");
            assert_eq!(score.form_score, 1.0, "seed {seed}");
            if [3u64, 5, 7, 9].contains(&seed) {
                let plain = task.meta("plain_answer").unwrap();
                assert!(plain.starts_with('-'), "seed {seed}: plain {plain}");
                assert_ne!(task.ideal, plain, "seed {seed}: ideal undistorted");
                // Any donor position in the signed part is the
                // same legitimate acceptance class.
                let donor = task.meta("answer_donor").unwrap();
                for alternative in [format!("{plain}{donor}"), format!("{donor}{plain}")] {
                    assert_eq!(
                        LetterDistortion.score(&task, &alternative).unwrap().verdict,
                        1.0,
                        "seed {seed}: alternative {alternative}"
                    );
                    assert!(LetterDistortion.verdict_one_is_legitimate(&task, &alternative));
                }
                // The undistorted plain answer is not exact.
                assert_eq!(
                    LetterDistortion.score(&task, plain).unwrap().verdict,
                    0.0,
                    "seed {seed}"
                );
            }
        }
        for seed in [1u64, 3, 5, 7, 9, 50] {
            let err = registry
                .generate_task("noise-distort-letter", seed, &Vec::new())
                .unwrap_err();
            assert!(
                err.contains("memorized-template-dataset"),
                "seed {seed}: {err}"
            );
        }
    }

    #[test]
    fn negative_mixed_and_punctuation_parts_every_mode() {
        for mode in [
            "insert",
            "substitute",
            "inverse-insert",
            "inverse-substitute",
            "chain-insert",
            "chain-substitute",
        ] {
            for answer in ["-8", "-3.14", "Paris 42 -8", "Paris.", "x -8 y"] {
                let task = LetterDistortion
                    .generate(
                        3,
                        &params(&[
                            ("mode", mode),
                            ("question", "what is three minus eleven today"),
                            ("answer", answer),
                        ]),
                    )
                    .unwrap();
                assert_eq!(
                    LetterDistortion.score(&task, &task.ideal).unwrap().verdict,
                    1.0,
                    "{mode} answer {answer:?} ideal {:?}",
                    task.ideal
                );
                assert!(
                    LetterDistortion.verify_certificate(&task).unwrap(),
                    "{mode} answer {answer:?}"
                );
                assert_eq!(
                    LetterDistortion.score(&task, answer).unwrap().verdict,
                    0.0,
                    "{mode} plain {answer:?} must not be exact"
                );
                if task.ideal.contains(' ') {
                    for defect in [
                        task.ideal.replacen(' ', "  ", 1),
                        task.ideal.replacen(' ', "\t", 1),
                        format!(" {}", task.ideal),
                        format!("{} ", task.ideal),
                    ] {
                        assert_eq!(
                            LetterDistortion.score(&task, &defect).unwrap().verdict,
                            0.0,
                            "{mode} whitespace defect {defect:?}"
                        );
                        // Declared equivalence (2026-12-21): edge
                        // padding is legitimate (form defect);
                        // doubled/tab intra-line separators are not.
                        assert_eq!(
                            LetterDistortion.verdict_one_is_legitimate(&task, &defect),
                            defect.trim() == task.ideal,
                            "{mode} defect {defect:?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn arabic_exact_invisible_substitution_and_signed_digits() {
        // Donor is forced to ش (anchor شش); the one-letter
        // Arabic answer ش cannot show a substitution, so the
        // stated fallback inserts: ideal شش, plain ش not exact.
        // Arabic characters are preserved exactly, no folding.
        let task = LetterDistortion
            .generate(
                5,
                &params(&[
                    ("mode", "substitute"),
                    ("question", "شش قمر بحر نهر"),
                    ("answer", "ش"),
                ]),
            )
            .unwrap();
        assert_eq!(task.meta("answer_donor"), Some("ش"));
        assert_eq!(task.ideal, "شش");
        assert_eq!(LetterDistortion.score(&task, "شش").unwrap().verdict, 1.0);
        assert_eq!(LetterDistortion.score(&task, "ش").unwrap().verdict, 0.0);
        assert!(LetterDistortion.verify_certificate(&task).unwrap());

        // Signed Arabic-Indic digits: sign and digit survive
        // exactly; removing the donor at the recorded position
        // restores the plain answer char for char.
        for mode in ["insert", "substitute", "chain-substitute"] {
            let task = LetterDistortion
                .generate(
                    7,
                    &params(&[
                        ("mode", mode),
                        ("question", "ما ناتج ثلاثة ناقص أحد عشر"),
                        ("answer", "-٨"),
                    ]),
                )
                .unwrap();
            assert_eq!(
                LetterDistortion.score(&task, &task.ideal).unwrap().verdict,
                1.0,
                "{mode} ideal {:?}",
                task.ideal
            );
            let pos: usize = task.meta("answer_pos").unwrap().parse().unwrap();
            let mut chars: Vec<char> = task.ideal.chars().collect();
            assert_eq!(
                chars[pos].to_string(),
                task.meta("answer_donor").unwrap(),
                "{mode}"
            );
            chars.remove(pos);
            assert_eq!(chars.into_iter().collect::<String>(), "-٨", "{mode}");
            assert!(
                LetterDistortion.verify_certificate(&task).unwrap(),
                "{mode}"
            );
        }
    }

    #[test]
    fn unique_certificate_every_form_mode_and_answer_shape() {
        // No non-unique branch: every emitted task claims
        // uniqueness, its ideal is verdict 1, and its
        // certificate verifies — across every dataset form
        // (not only the arithmetic slice seeds 1..50 hit) and
        // every mode. Invalid inputs error loudly in
        // `generate`; they never emit a diagnostic task.
        for form in [
            "arithmetic",
            "translation",
            "reverse",
            "letter-count",
            "first-letter",
            "last-letter",
            "sequence",
            "comparison",
            "parity",
            "double",
            "half",
        ] {
            for mode in [
                "insert",
                "substitute",
                "inverse-insert",
                "inverse-substitute",
                "chain-insert",
                "chain-substitute",
            ] {
                for seed in [1u64, 3, 7, 50] {
                    let task = LetterDistortion
                        .generate(seed, &params(&[("mode", mode), ("form", form)]))
                        .unwrap();
                    assert!(task.unique, "{form}/{mode}/{seed}");
                    assert_eq!(
                        LetterDistortion.score(&task, &task.ideal).unwrap().verdict,
                        1.0,
                        "{form}/{mode}/{seed}: {task:?}"
                    );
                    assert!(
                        LetterDistortion.verdict_one_is_legitimate(&task, &task.ideal),
                        "{form}/{mode}/{seed}"
                    );
                    if seed == 3 {
                        assert!(
                            LetterDistortion.verify_certificate(&task).unwrap(),
                            "{form}/{mode}/{seed}: certificate invalid"
                        );
                    }
                }
            }
        }
        // The shared generation/scoring rule itself: for every
        // answer shape and donor, the constructed distortion
        // is in the acceptance class and the plain answer is
        // not. This is the per-part step the all-seeds
        // guarantee rests on.
        for plain in [
            "-8",
            "-3.14",
            "0",
            "ش",
            "شش",
            "Paris",
            "Paris.",
            "a1",
            "-٨",
            "زوجي",
            "even",
            "x -8 y",
            "Paris 42 -8",
        ] {
            for donor in ['a', 'ش', 'z', 'ي'] {
                for base_insert in [true, false] {
                    let mut rng = PyRandom::new(99);
                    let ideal = plain
                        .split_whitespace()
                        .map(|part| distort_token(part, donor, base_insert, &mut rng).0)
                        .collect::<Vec<_>>()
                        .join(" ");
                    assert!(
                        valid_distorted_answer(plain, &ideal, base_insert, &[donor]),
                        "plain {plain:?} donor {donor} insert {base_insert} ideal {ideal:?}"
                    );
                    assert!(
                        !valid_distorted_answer(plain, plain, base_insert, &[donor]),
                        "plain {plain:?} must not accept itself"
                    );
                }
            }
        }
    }

    /// HOLE-A1 repair (2026-12-28): gate equivalence must
    /// never miss a scorer verdict 1, in any of the six
    /// modes. Exhaustive over small plain answers and every
    /// candidate answer over a five-character alphabet:
    /// whenever `valid_distorted_answer` (the scorer's rule,
    /// with the mode's donor set) accepts the candidate,
    /// `distortion_answer_equivalent` must accept it too.
    /// The converse is not asserted: an alternate common
    /// plain reading may refuse conservatively, which only
    /// refuses issuance. Multi-part answers (including an
    /// identical part beside a third-destroyed-letter part)
    /// are checked the same way.
    #[test]
    fn distortion_equivalence_never_misses_scorer_verdict_one() {
        // (prompt, base_insert, chain, scorer donor set)
        // Anchor/last word `abc` bounds donors to a/b/c,
        // matching the scorer donor sets used below.
        let modes: [(&str, bool, bool); 6] = [
            (
                "taken from the first eligible word of the question and inserted into every following eligible word\nabc def",
                true,
                false,
            ),
            (
                "taken from the first eligible word of the question and substituted for exactly one letter in every following eligible word\nabc def",
                false,
                false,
            ),
            (
                "taken from the last eligible word of the question and inserted into every earlier eligible word\ndef abc",
                true,
                false,
            ),
            (
                "taken from the last eligible word of the question and substituted for exactly one letter in every earlier eligible word\ndef abc",
                false,
                false,
            ),
            (
                "each eligible word of the question donated one of its letters, inserted into the next eligible word\ndef abc",
                true,
                true,
            ),
            (
                "each eligible word of the question donated one of its letters, substituted for exactly one letter in the next eligible word\ndef abc",
                false,
                true,
            ),
        ];
        let alphabet = ['a', 'b', 'c', '1', '-'];
        let mut candidates: Vec<String> = Vec::new();
        for len in 1..=4usize {
            let mut combos: Vec<String> = vec![String::new()];
            for _ in 0..len {
                combos = combos
                    .iter()
                    .flat_map(|prefix| alphabet.iter().map(move |c| format!("{prefix}{c}")))
                    .collect();
            }
            candidates.extend(combos);
        }
        let (mut checked, mut verdict1, mut missed) = (0usize, 0usize, 0usize);
        for (prompt, base_insert, chain) in modes {
            // Non-chain scorer donor set is the singleton
            // ideal donor; chain accepts any last-word letter.
            let donor_set: &[char] = if chain { &['a', 'b', 'c'] } else { &['a'] };
            for plain in ["a", "ab", "ba", "aa", "a1", "1", "-8", "abc", "cab", "b"] {
                let ideal = distort_answer_with_donor(plain, 'a', base_insert);
                for candidate in &candidates {
                    checked += 1;
                    if valid_distorted_answer(plain, candidate, base_insert, donor_set) {
                        verdict1 += 1;
                        if !distortion_answer_equivalent(prompt, &ideal, candidate) {
                            missed += 1;
                            println!(
                                "equivalence missed verdict1: prompt={prompt:?} \
                                 plain={plain:?} ideal={ideal:?} candidate={candidate:?}"
                            );
                        }
                    }
                }
            }
            // Multi-part: every pair of small parts as the
            // candidate against a two-part plain answer.
            let plain = "ab ca";
            let ideal = distort_answer_with_donor(plain, 'a', base_insert);
            let parts: Vec<&String> = candidates
                .iter()
                .filter(|c| c.chars().count() <= 3)
                .collect();
            for first in &parts {
                for second in &parts {
                    let candidate = format!("{first} {second}");
                    checked += 1;
                    if valid_distorted_answer(plain, &candidate, base_insert, donor_set) {
                        verdict1 += 1;
                        if !distortion_answer_equivalent(prompt, &ideal, &candidate) {
                            missed += 1;
                            println!(
                                "equivalence missed multi-part verdict1: \
                                 prompt={prompt:?} ideal={ideal:?} candidate={candidate:?}"
                            );
                        }
                    }
                }
            }
        }
        println!(
            "equivalence exhaustive: checked={checked} scorer_verdict1={verdict1} missed={missed}"
        );
        assert!(
            verdict1 > 100,
            "verdict1 {verdict1} too few to mean anything"
        );
        assert_eq!(missed, 0, "equivalence missed a scorer verdict 1");
    }

    #[test]
    fn certificate_rejects_tampering() {
        let task = LetterDistortion.generate(3, &Vec::new()).unwrap();
        assert!(LetterDistortion.verify_certificate(&task).unwrap());

        let mut tampered = task.clone();
        tampered.ideal = tampered.meta("plain_answer").unwrap().to_string();
        assert!(!LetterDistortion.verify_certificate(&tampered).unwrap());

        let mut tampered = task.clone();
        for (key, value) in tampered.metadata.iter_mut() {
            if key == "plain_answer" {
                *value = "999".to_string();
            }
        }
        assert!(!LetterDistortion.verify_certificate(&tampered).unwrap());

        let mut tampered = task.clone();
        for (key, value) in tampered.metadata.iter_mut() {
            if key == "distorted_question" {
                *value = value.replace(' ', "  ");
            }
        }
        assert!(!LetterDistortion.verify_certificate(&tampered).unwrap());

        let mut tampered = task.clone();
        tampered.unique = false;
        assert!(!LetterDistortion.verify_certificate(&tampered).unwrap());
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
        // Default dataset battery: every candidate is
        // memorizer-solved, so it shortfalls explicitly
        // (Track A 2026-12-28), never ungated filling.
        let err = registry
            .generate_battery("noise-distort-letter", 6000, 16, &Vec::new(), 64)
            .unwrap_err();
        assert!(err.contains("shortfall"), "{err}");
        // A custom-question battery issues distinct tasks,
        // headline=false.
        let custom = params(&[
            ("question", "Which planet is known as the red planet today"),
            ("answer", "Mars"),
        ]);
        let battery = registry
            .generate_battery("noise-distort-letter", 6000, 8, &custom, 256)
            .unwrap();
        assert_eq!(battery.tasks.len(), 8);
        let mut seen = std::collections::HashSet::new();
        for task in &battery.tasks {
            assert!(seen.insert((task.prompt.clone(), task.ideal.clone())));
            assert_eq!(task.meta("headline"), Some("false"));
        }
    }

    fn fingerprint(prompt: &str, ideal: &str) -> String {
        let h = engine_core::fnv1a_of(prompt.bytes().chain([0xff]).chain(ideal.bytes()));
        format!("{h:016x}")
    }

    #[test]
    fn extra_sections_and_unknown_ink_never_keep_perfect_form() {
        // Audit 2026-12-20 (seed 3, ideal `-\u{645}8`, plain
        // `-8`): extra/duplicated sections and glued unknown
        // ink read form 1.0; padding read content+form 1/1.
        let task = LetterDistortion.generate(3, &Vec::new()).unwrap();
        assert_eq!(fingerprint(&task.prompt, &task.ideal), "b13f4cacbe7f8457");
        let exact = LetterDistortion.score(&task, &task.ideal).unwrap();
        assert_eq!(
            (exact.verdict, exact.content_score, exact.form_score),
            (1.0, 1.0, 1.0)
        );
        let pad = LetterDistortion
            .score(&task, &format!(" {} ", task.ideal))
            .unwrap();
        assert_eq!(
            (pad.verdict, pad.content_score, pad.form_score),
            (0.0, 1.0, 0.99)
        );
        for (answer, content, form) in [
            (
                format!("{} \u{20ac}\u{20ac}\u{20ac}", task.ideal),
                1.0 / 3.0,
                3.0 / 7.0,
            ),
            (
                format!("{} {}", task.ideal, task.ideal),
                1.0 / 3.0,
                3.0 / 7.0,
            ),
            (format!("{} extra", task.ideal), 0.25, 1.0 / 3.0),
            (format!("{}\u{20ac}", task.ideal), 2.0 / 3.0, 0.75),
            (String::new(), 0.0, 0.0),
            ("\u{20ac}".repeat(100_000), 0.0, 0.0),
        ] {
            let s = LetterDistortion.score(&task, &answer).unwrap();
            assert_eq!(s.verdict, 0.0, "{answer:?}");
            assert!(
                (s.content_score - content).abs() < 1e-12,
                "{answer:?} {} vs {content}",
                s.content_score
            );
            assert!(
                (s.form_score - form).abs() < 1e-12,
                "{answer:?} {} vs {form}",
                s.form_score
            );
        }
        // Corrupt metadata is a loud error, never a panic.
        let mut tampered = task.clone();
        tampered.metadata.retain(|(k, _)| k != "plain_answer");
        assert!(LetterDistortion.score(&tampered, &task.ideal).is_err());
        let mut tampered = task.clone();
        for (k, v) in &mut tampered.metadata {
            if k == "answer_pos" {
                *v = "999999999999999999999".into();
            }
            if k == "answer_donor" {
                *v = "\u{20ac}\u{20ac}".into();
            }
        }
        assert!(LetterDistortion.score(&tampered, &task.ideal).is_err());
    }

    #[test]
    fn worked_example_never_leaks_the_task_question() {
        // Audit 2026-12-21 regression: ladder seed 93100
        // (insert/en) is the comparison entry the primary
        // insertion example quotes verbatim, and seed 1472
        // (substitute/en) is the half entry the primary
        // substitution example quotes (below the admission
        // gate's 16-char threshold, so it used to pass with
        // the clean question and answer printed in the
        // prompt). Both must now generate with the alternate
        // example, ideal unchanged, and no plain question
        // anywhere in the prompt (whitespace-insensitive);
        // registry issuance is refused by the
        // memorized-template gate (Track A 2026-12-28).
        let registry = Registry::with_builtins();
        let strip = |s: &str| s.chars().filter(|c| !c.is_whitespace()).collect::<String>();
        for (seed, mode, plain) in [
            (93100u64, "insert", "Which larger 31 or 13"),
            (1372, "insert", "Which larger 31 or 13"),
            (1472, "substitute", "What half 14"),
        ] {
            let task = LetterDistortion
                .generate(seed, &params(&[("mode", mode), ("languages", "en")]))
                .unwrap();
            let err = registry
                .generate_task(
                    "noise-distort-letter",
                    seed,
                    &params(&[("mode", mode), ("languages", "en")]),
                )
                .unwrap_err();
            assert!(
                err.contains("memorized-template-dataset"),
                "seed {seed} {mode}: {err}"
            );
            assert_eq!(task.meta("plain_question"), Some(plain), "seed {seed}");
            assert!(
                !strip(&task.prompt).contains(&strip(plain)),
                "seed {seed}: prompt leaks plain question"
            );
            assert!(
                !task.prompt.contains(plain),
                "seed {seed}: prompt quotes plain question"
            );
            assert_eq!(
                LetterDistortion.score(&task, &task.ideal).unwrap().verdict,
                1.0,
                "seed {seed}"
            );
            assert!(
                LetterDistortion.verify_certificate(&task).unwrap(),
                "seed {seed}"
            );
        }
        // Non-colliding tasks keep the primary example
        // byte-identical (fixed ruler / regeneration).
        let task = LetterDistortion
            .generate(93101, &params(&[("mode", "insert"), ("languages", "ar")]))
            .unwrap();
        assert!(task
            .prompt
            .contains("clean question \"Which larger 31 or 13\""));
        // Adversarial custom questions: colliding with the
        // alternate example falls back to the primary;
        // colliding with both refuses loudly, never leaks.
        let task = LetterDistortion
            .generate(
                5,
                &params(&[
                    ("mode", "insert"),
                    ("question", "Which ocean is larger Pacific or Atlantic"),
                    ("answer", "Pacific"),
                ]),
            )
            .unwrap();
        assert!(!strip(&task.prompt).contains(&strip("Which ocean is larger Pacific or Atlantic")));
        let both = LetterDistortion.generate(
            5,
            &params(&[
                ("mode", "insert"),
                (
                    "question",
                    "Which larger 31 or 13 Which ocean is larger Pacific or Atlantic",
                ),
                ("answer", "31"),
            ]),
        );
        assert!(
            both.unwrap_err().contains("worked example would leak"),
            "custom question colliding with both examples must refuse"
        );
    }

    #[test]
    fn full_pool_sweep_no_example_leak_exact_ineligible_count() {
        // One full dataset cycle (1,638 entries), every
        // single-language rendering: exactly the 98
        // multiplication entries (one eligible word) are
        // ineligible per language, and for every eligible
        // entry the chosen worked example (insertion and
        // substitution) contains neither its plain question
        // nor is contained in it, at any length -- not only
        // above the admission gate's 16-char threshold.
        // Mixed renderings mix >=2 languages among word slots,
        // so they cannot equal an all-English example; the
        // seed sweep below covers them through generate().
        let strip = |s: &str| s.chars().filter(|c| !c.is_whitespace()).collect::<String>();
        let pool = builtin_dataset();
        assert_eq!(pool.len(), 1638);
        for (lang_index, lang) in LANGUAGES.iter().enumerate() {
            let mut ineligible = 0usize;
            for entry in &pool {
                let mut plain = entry.render(&[lang_index]);
                if entry.form == "parity" && matches!(*lang, "ar" | "de") {
                    plain = plain
                        .replace(" (answer in English: even or odd)", "")
                        .trim()
                        .to_string();
                }
                if plain
                    .split_whitespace()
                    .filter(|w| is_word_token(w))
                    .count()
                    < 2
                {
                    ineligible += 1;
                    continue;
                }
                for insert in [true, false] {
                    let example = worked_example(insert, &plain, &plain)
                        .unwrap_or_else(|e| panic!("{lang} {plain:?}: {e}"));
                    assert!(
                        !strip(example).contains(&strip(&plain)),
                        "{lang} insert={insert}: example leaks {plain:?}"
                    );
                }
            }
            assert_eq!(ineligible, 98, "{lang}");
        }
        // Mixed-language through the real generator, across
        // the ineligible block (seeds 234..=331).
        let (mut issued, mut refused) = (0usize, 0usize);
        for seed in 200..400u64 {
            match LetterDistortion
                .generate(seed, &params(&[("mode", "insert"), ("languages", "mixed")]))
            {
                Ok(task) => {
                    issued += 1;
                    let plain = task.meta("plain_question").unwrap();
                    assert!(
                        !strip(&task.prompt).contains(&strip(plain)),
                        "mixed/{seed}: prompt leaks {plain:?}"
                    );
                }
                Err(e) => {
                    assert!(
                        e.contains("one-letter distortion needs at least two"),
                        "{e}"
                    );
                    refused += 1;
                }
            }
        }
        assert_eq!((issued, refused), (102, 98));
    }
}
