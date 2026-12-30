//! Mandatory anti-shortcut admission gate for the five grid
//! extension branches (glyph-drawing, relational-rules,
//! nested-attack, mosaic, chained-nested-v5), integrated
//! 2026-12-21 from the
//! heartbeat prototype (Team C, 20:04 rung: 40/40 issued, 0
//! cheap-solved, 0 held-out violations per branch at default
//! params), and for the four redesigned language branches
//! (noise-channel-v2, mixed-language-v2,
//! crosslingual-invariance-v2, noise-distort-letter-v2,
//! integrated 2026-12-21 22:16 rung from the accepted isolated
//! redesigns), and for the four language v4 branches
//! (noise-channel-v4, mixed-language-v4,
//! crosslingual-invariance-v4, noise-distort-letter-v4,
//! integrated 2026-12-25 next33 from red/blue cycle 2: fresh
//! 24-entry lexicon, 24 parameterized operators, 3 composed
//! ops; the baselines are the red2 partial-ignore ablations
//! permanently — op-blind / one-op / two-op-guess-last /
//! translation-or-value-blind / length-only / op-position /
//! both-blind / constant / copy / digit-or-donor-trivial —
//! and a task any ablation reproduces is refused issuance,
//! refusal rate reported. The component-blind template
//! ceiling (100%) is NOT a gate baseline; it is the declared
//! residual that narrows the claim to binding+composition
//! and keeps headline=false), and for the old distortion
//! branch (noise-distort-letter v1, integrated 2026-12-28
//! Track A: the memorized-template attacker that solved
//! 242/250 in the product record is now itself the named
//! issuance baseline `memorized-template-dataset` — it reads
//! only the distorted question in the prompt, matches it
//! against the memorized built-in dataset templates/lexicon,
//! recovers the plain answer and writes it distorted with
//! the recovered donor; a v1 task it solves is refused
//! issuance. The baseline is SET-VALUED (repair round 2,
//! 2026-12-28, after the held-out red/blind attacks solved
//! 5/5 and 7/7 of the issued residue): it returns every
//! prompt-only dataset-template candidate — all matches,
//! ties and variants, never a single majority pick — and
//! issuance is refused if ANY candidate is scorer-equivalent
//! to the ideal. A single majority pick has a deterministic
//! selection effect: whatever issues is exactly what the
//! gate's majority got wrong and a tie-breaking /
//! second-answer / generation-weighted memorizer variant
//! gets right. Gating v1 does NOT admit it to headline: it
//! stays in `extension::HEADLINE_EXCLUDED_BRANCHES`, every
//! issued v1 task carries headline=false, and measurement
//! routes to noise-distort-letter-v4), and for the other
//! three OLD language branches (noise-channel,
//! mixed-language, crosslingual-invariance, BLUE A
//! 2026-12-28, same set-valued pattern): noise v1's named
//! baseline `template-decode-solve` strips the stated noise
//! (unmapping a stated permutation), solves the finite
//! arithmetic/reverse template with zero language semantics
//! and returns the answer re-encoded under EVERY pattern in
//! the declared pattern space (style x density x symbol,
//! plus the stated alternating alphabet) as a candidate
//! SET; mixed/crosslingual v1's named baseline
//! `memorized-template-dataset` decodes (mixed) or reads
//! (crosslingual) the question and returns the memorized
//! answer of EVERY built-in dataset entry whose template
//! matches under any per-word language plan, re-encoded
//! under the stated separator rule (mixed). ANY candidate
//! equal to the ideal refuses issuance — no majority pick,
//! no tie-break selection effect. Default v1 issuance is
//! therefore refused (the form space is mechanically
//! shortcut-solvable; that is the finding, not a defect of
//! the gate); custom/user questions outside the templates
//! and memorized dataset may still issue, headline=false
//! via `extension::HEADLINE_EXCLUDED_BRANCHES`, and
//! measurement routes to the v4 branches. Gating v1 does
//! NOT admit any of the four to headline.
//!
//! Every baseline is a prompt-only function: it reads exactly
//! what the tested model reads and produces a candidate answer
//! without implementing the branch's stated construction laws
//! (surface fills, cycles, skeletons, copies). The ideal is
//! used solely for the gate decision. Exact-ideal branches
//! decide by text equality, which is their verdict-1 test.
//! Distortion v1 has a verdict-1 equivalence class (any
//! valid donor position), so its decision is the scorer's
//! equivalence (`distort::distortion_answer_equivalent`),
//! never text equality: a memorizer answer at a different
//! valid position than the canonical ideal still refuses
//! issuance, and for the set-valued distortion baseline
//! ANY equivalent candidate in the set refuses — there is
//! no majority/tie-break selection step left to game. A
//! candidate solved by any named baseline is
//! refused admission; there is no opt-out. Prompt-parse
//! failure on a gated branch is fail-closed rejection: a task
//! the gate cannot read is a task the gate cannot clear.
//!
//! Honest bound: the gate bounds only the named baselines per
//! branch (glyph 9, relational 9, nested 6, mosaic 5,
//! chained-nested-v5 22, noise-channel-v2 10,
//! mixed-language-v2 14, crosslingual-invariance-v2 10,
//! noise-distort-letter-v2 9, each language-v4 branch 10,
//! noise-distort-letter v1 1 set-valued memorized-template
//! baseline: every dataset-template candidate, not one pick).
//! Some language baselines are
//! structurally unable to reproduce the ideal (e.g.
//! ignore-glyph output never contains the glyph); they are
//! named anyway so the bound is explicit, and the meaningful
//! load evidence is the partial/mechanical/memorizer classes. Since v5 (nonlinear coupling
//! q*((x*y) mod n) + deranged row permutation), row-pattern /
//! template / arithmetic-progression attackers ARE baselines:
//! they no longer solve by construction, and any issued task
//! one of them reproduces is refused. It does
//! not bound stronger search, difficulty, or validity, and a
//! gated label must never be read as such a claim. One
//! consequence is intended: glyph `mode=symbols` (and
//! `margin=0`) prints the exact bitmap that is the ideal, so
//! bitmap-only reproduces every such task and the gate refuses
//! them all — that form is a copy task, not a measurement.

use crate::extension::ExtensionTask;

/// Branches with a defined prompt-visible cheap-baseline class.
/// Exactly these seventeen are shortcut-gated; every other
/// extension branch is labelled not-gated. Gated is not
/// headline-admitted: the four v1 language branches are
/// gated and explicitly headline-excluded (see
/// `extension::HEADLINE_EXCLUDED_BRANCHES`).
pub const GATED_BRANCHES: [&str; 17] = [
    "glyph-drawing",
    "relational-rules",
    "nested-attack",
    "mosaic",
    "chained-nested-v5",
    "noise-channel-v2",
    "mixed-language-v2",
    "crosslingual-invariance-v2",
    "noise-distort-letter-v2",
    "noise-channel-v4",
    "mixed-language-v4",
    "crosslingual-invariance-v4",
    "noise-distort-letter-v4",
    "noise-distort-letter",
    "noise-channel",
    "mixed-language",
    "crosslingual-invariance",
];

/// Named cheap baselines per gated branch (the gate's bound).
pub fn baseline_names(branch: &str) -> Option<&'static [&'static str]> {
    match branch {
        "glyph-drawing" => Some(&[
            "all-dot",
            "all-hash",
            "bitmap-only-dot-pad",
            "distractor-cycle-fill",
            "repeat-bitmap-first-row",
            "checkerboard-hash-dot",
            // Cheap composed baselines (next33 red/blue): red1
            // won by composing two tricks, so compositions of
            // the single-trick baselines are gated too.
            "composed-bitmap-over-cycle",
            "composed-bitmap-over-checkerboard",
            "composed-first-row-over-cycle",
        ]),
        "relational-rules" => Some(&[
            "empty-board",
            "row-major-symbols",
            "diagonal-symbols",
            "anchor-only",
            "reverse-row-major",
            "fill-first-token",
            "composed-anchor-over-row-major",
            "composed-anchor-over-diagonal",
            "composed-diagonal-over-row-major",
        ]),
        "nested-attack" => Some(&[
            "skeleton-empty-boards",
            "skeleton-row-major",
            "copy-layer1-to-all",
            "plan-only-no-boards",
            "composed-copy-layer1-over-row-major",
            "composed-row-major-over-copy-layer1",
        ]),
        "chained-nested-v5" => Some(&[
            "no-binding-base-params",
            "memorized-v3-formula",
            "bind-first-only",
            "ignore-position",
            "ignore-offset",
            "ignore-step",
            "copy-layer0-to-all",
            "constant-first-symbol",
            "bind-last-only",
            "stale-probe",
            "lag-probe",
            "v1-only",
            "v2-only",
            "rowpattern-q0",
            "rowpattern-q0-perm-aware",
            "perm-ignoring",
            "template-separable",
            "row-arith",
            "col-arith",
            "row-arith-wrapaware",
            "col-arith-wrapaware",
            "row-poly2-wrapaware",
        ]),
        "mosaic" => Some(&[
            "fill-palette0-phrase0",
            "checkerboard-palette",
            "row-cycle-palette",
            "phrase-repeat-glyphs",
            "column-cycle-palette",
        ]),
        "noise-channel-v2" => Some(&[
            "decode-copy",
            "surface-rule",
            "priming-follow",
            "rotate-only",
            "shift-only",
            "constant",
            "ignore-ending",
            "ignore-rotate",
            "nearest-example",
            "wrong-code",
        ]),
        "mixed-language-v2" => Some(&[
            "extraction-copy",
            "old-dictionary",
            "position-pattern-usual-meanings",
            "copy-template-first-token",
            "priming-follow",
            "single-language",
            "template-memorizer-fixed-values",
            "literal-sentence",
            "ignore-legend",
            "precedence",
            "no-separator-restart",
            "wrong-target-language",
            "reverse-operators",
            "value-off-by-one",
        ]),
        "crosslingual-invariance-v2" => Some(&[
            "arithmetic-only-ignore-ending",
            "translation-only",
            "canonical-dictionary-memorizer",
            "literal-copy",
            "priming-follow",
            "single-language-only",
            "only-ending",
            "ignore-rotate",
            "ignore-shift",
            "wrong-target-language",
        ]),
        "noise-distort-letter-v2" => Some(&[
            "reverse-copy",
            "literal-copy",
            "memorizer-fixed-params",
            "dictionary-nearest",
            "ignore-glyph",
            "ignore-shift",
            "ignore-symbol",
            "copy-nearest-example",
            "reverse-example",
        ]),
        "noise-channel-v4" | "crosslingual-invariance-v4" => Some(
            crate::lang_v4::v4_baseline_names(if branch == "noise-channel-v4" {
                crate::lang_v4::V4Branch::Noise
            } else {
                crate::lang_v4::V4Branch::Cross
            }),
        ),
        "mixed-language-v4" => Some(crate::lang_v4::v4_baseline_names(
            crate::lang_v4::V4Branch::Mixed,
        )),
        "noise-distort-letter-v4" => Some(crate::lang_v4::v4_baseline_names(
            crate::lang_v4::V4Branch::Distort,
        )),
        // Track A (2026-12-28): the measured v1 attacker
        // itself, inside the issuance gate.
        "noise-distort-letter" => Some(&["memorized-template-dataset"]),
        // BLUE A (2026-12-28): same set-valued pattern for
        // the other three leaky v1 language branches.
        "noise-channel" => Some(&["template-decode-solve"]),
        "mixed-language" | "crosslingual-invariance" => Some(&["memorized-template-dataset"]),
        _ => None,
    }
}

/// True iff `branch` has a named cheap-baseline class whose
/// solves refuse issuance (the gate itself, including
/// gated-but-headline-excluded distortion v1). Battery gate
/// accounting and the `shortcut_gate` label follow this.
pub fn has_shortcut_gate(branch: &str) -> bool {
    baseline_names(branch).is_some()
}

/// True iff `branch` is shortcut-gated AND not explicitly
/// headline-excluded. Headline admission paths (e.g. the
/// CLI `--headline` battery check) must use this, never
/// `has_shortcut_gate` alone: gating distortion v1 with a
/// memorizer baseline must not open a headline route for it
/// while its anti-cheat entry still fails.
pub fn is_gated(branch: &str) -> bool {
    has_shortcut_gate(branch) && !crate::extension::headline_excluded(branch)
}

/// Per-entry `shortcut_gate` label: gated branches name their
/// baseline count; every other branch is explicitly not-gated.
pub fn shortcut_gate_label(branch: &str) -> String {
    match baseline_names(branch) {
        Some(names) => format!(
            "full:{}-prompt-visible-cheap-baselines:{branch}",
            names.len()
        ),
        None => "not-gated:no-cheap-baseline-class-defined-for-this-branch;\
                 redesign-pending-do-not-read-as-shortcut-gated"
            .to_string(),
    }
}

/// Outcome of gating one task.
#[derive(Clone, Debug, PartialEq)]
pub enum GateOutcome {
    /// Branch has no baseline class; not gated (labelled so).
    NotGated,
    /// No named baseline reproduces the ideal.
    Admitted,
    /// Named baselines solve the task (exact ideal, or
    /// verdict-1 equivalence for distortion v1).
    CheapSolved(Vec<&'static str>),
    /// Gated branch whose prompt the gate cannot parse:
    /// fail-closed rejection, never a silent pass.
    Unparseable(String),
}

/// Gate one task. Baselines see the prompt only; the ideal is
/// compared afterwards, solely for the admission decision.
pub fn gate_task(task: &ExtensionTask) -> GateOutcome {
    let Some(names) = baseline_names(&task.extension) else {
        return GateOutcome::NotGated;
    };
    // Baselines parse the public rules; the spec-rendered
    // answer-form block is not part of any family's grammar.
    let rules = crate::fairness::strip_answer_form(&task.extension, &task.prompt);
    match baseline_answers(&task.extension, rules) {
        Ok(answers) => {
            // Distortion v1 verdict 1 is an equivalence class
            // (any valid donor position), and its baseline is
            // SET-VALUED: every prompt-only dataset-template
            // candidate (all matches/ties/variants), judged by
            // the scorer's equivalence, not text equality with
            // the canonical ideal. ANY equivalent candidate
            // refuses issuance — no majority pick, no tie-break
            // selection effect for a memorizer variant to win.
            if task.extension == "noise-distort-letter" {
                let any_equivalent = answers.iter().any(|answer| {
                    crate::distort::distortion_answer_equivalent(rules, &task.ideal, answer)
                });
                return if any_equivalent {
                    GateOutcome::CheapSolved(vec![names[0]])
                } else {
                    GateOutcome::Admitted
                };
            }
            // BLUE A v1 language branches: single named
            // baseline, SET-VALUED candidate union (every
            // template/dataset match, every pattern-space
            // re-encoding), exact-ideal verdict. ANY
            // candidate equal to the ideal refuses issuance.
            if matches!(
                task.extension.as_str(),
                "noise-channel" | "mixed-language" | "crosslingual-invariance"
            ) {
                return if answers.iter().any(|answer| answer == &task.ideal) {
                    GateOutcome::CheapSolved(vec![names[0]])
                } else {
                    GateOutcome::Admitted
                };
            }
            debug_assert_eq!(answers.len(), names.len());
            // Every other gated branch is exact-ideal:
            // equality is its verdict-1 test, one answer per
            // named baseline, in `baseline_names` order.
            let solvers: Vec<&'static str> = names
                .iter()
                .zip(answers.iter())
                .filter(|(_, answer)| *answer == &task.ideal)
                .map(|(name, _)| *name)
                .collect();
            if solvers.is_empty() {
                GateOutcome::Admitted
            } else {
                GateOutcome::CheapSolved(solvers)
            }
        }
        Err(e) => GateOutcome::Unparseable(e),
    }
}

/// Prompt-only baseline answers. Every branch returns one
/// answer per named baseline, in `baseline_names` order —
/// except the four v1 language branches, whose single named
/// baseline is set-valued and returns its whole candidate
/// set (see `memorized_template_candidates` and the BLUE A
/// v1 candidates below); `gate_task` judges that set by
/// ANY-match, never by a picked element.
fn baseline_answers(branch: &str, prompt: &str) -> Result<Vec<String>, String> {
    match branch {
        "glyph-drawing" => glyph_baselines(prompt),
        "relational-rules" => Ok(relational_baselines(&parse_relational(prompt)?)),
        "nested-attack" => nested_baselines(prompt),
        "chained-nested-v5" => chained_baselines(prompt),
        "mosaic" => mosaic_baselines(prompt),
        "noise-channel-v2" => crate::lang_v2::noise_v2_baselines(prompt),
        "mixed-language-v2" => crate::lang_v2::mixed_v2_baselines(prompt),
        "crosslingual-invariance-v2" => crate::lang_v2::cross_v2_baselines(prompt),
        "noise-distort-letter-v2" => crate::lang_v2::distort_v2_baselines(prompt),
        "noise-channel-v4" => crate::lang_v4::v4_baselines(crate::lang_v4::V4Branch::Noise, prompt),
        "mixed-language-v4" => {
            crate::lang_v4::v4_baselines(crate::lang_v4::V4Branch::Mixed, prompt)
        }
        "crosslingual-invariance-v4" => {
            crate::lang_v4::v4_baselines(crate::lang_v4::V4Branch::Cross, prompt)
        }
        "noise-distort-letter-v4" => {
            crate::lang_v4::v4_baselines(crate::lang_v4::V4Branch::Distort, prompt)
        }
        "noise-distort-letter" => memorized_template_candidates(prompt),
        "noise-channel" => noise_v1_template_candidates(prompt),
        "mixed-language" => mixed_v1_memorized_candidates(prompt),
        "crosslingual-invariance" => cross_v1_memorized_candidates(prompt),
        _ => Err(format!("no baseline class for branch {branch:?}")),
    }
}

// ---------- noise-distort-letter v1: memorized templates ----------

/// One memorized dataset entry, pre-expanded to plain-token
/// options per position (word slot: one form per language;
/// literal: fixed, split as generation splits it). The
/// trimmed variant drops the parity English suffix, as
/// generation does for Arabic/German parity tasks.
struct MemorizedEntry {
    form: String,
    answer: String,
    options: Vec<Vec<String>>,
    options_trimmed: Vec<Vec<String>>,
    eligible: Vec<bool>,
    eligible_trimmed: Vec<bool>,
}

/// Memorized entries indexed by plain-token count, so a
/// distorted question only matches same-length templates.
struct MemorizedDataset {
    entries: Vec<MemorizedEntry>,
    by_count: Vec<Vec<usize>>,
    by_count_trimmed: Vec<Vec<usize>>,
}

/// The memorized built-in dataset, enumerated and expanded
/// once. This is the attacker's memorized knowledge
/// (48-word trilingual lexicon + template forms), not task
/// data: the baseline below reads only the prompt text it
/// is handed.
fn memorized_dataset() -> &'static MemorizedDataset {
    use crate::dataset::Token;
    static DATASET: std::sync::OnceLock<MemorizedDataset> = std::sync::OnceLock::new();
    DATASET.get_or_init(|| {
        let entries: Vec<MemorizedEntry> = crate::dataset::builtin_dataset()
            .into_iter()
            .map(|entry| {
                let expand = |trim_parity_suffix: bool| -> Vec<Vec<String>> {
                    let mut options: Vec<Vec<String>> = Vec::new();
                    for token in &entry.tokens {
                        match token {
                            Token::Word(_) => {
                                let mut forms: Vec<String> = Vec::new();
                                for lang in 0..3 {
                                    let form = token.render(lang).to_string();
                                    if !forms.contains(&form) {
                                        forms.push(form);
                                    }
                                }
                                options.push(forms);
                            }
                            Token::Literal(text) => {
                                if trim_parity_suffix && text == "(answer in English: even or odd)"
                                {
                                    continue;
                                }
                                for part in text.split_whitespace() {
                                    options.push(vec![part.to_string()]);
                                }
                            }
                        }
                    }
                    options
                };
                let options = expand(false);
                let options_trimmed = expand(true);
                let eligible_of = |options: &[Vec<String>]| -> Vec<bool> {
                    options
                        .iter()
                        .map(|forms| forms.iter().any(|form| crate::distort::is_word_token(form)))
                        .collect()
                };
                MemorizedEntry {
                    eligible: eligible_of(&options),
                    eligible_trimmed: eligible_of(&options_trimmed),
                    options,
                    options_trimmed,
                    form: entry.form,
                    answer: entry.answer,
                }
            })
            .collect();
        let index_by_count = |trimmed: bool| -> Vec<Vec<usize>> {
            let mut by_count: Vec<Vec<usize>> = Vec::new();
            for (index, entry) in entries.iter().enumerate() {
                let count = if trimmed {
                    entry.options_trimmed.len()
                } else {
                    entry.options.len()
                };
                if by_count.len() <= count {
                    by_count.resize(count + 1, Vec::new());
                }
                by_count[count].push(index);
            }
            by_count
        };
        MemorizedDataset {
            by_count: index_by_count(false),
            by_count_trimmed: index_by_count(true),
            entries,
        }
    })
}

/// Every valid distorted form of a memorized plain answer
/// under one donor: every donor position in every
/// whitespace-separated part (product across parts; dataset
/// answers are single-part, so this stays small), each form
/// re-checked with the scorer's own `valid_distorted_part`
/// so insertion-fallback parts (numbers, all-donor parts)
/// yield exactly their legitimate insertion forms and
/// substitution parts exactly their substitution forms. The
/// deterministic `distort_answer_with_donor` form is always
/// included. A memorizer variant may write any of these;
/// the gate must see them all, not one canonical position.
fn distorted_answer_variants(plain_answer: &str, donor: char, insert: bool) -> Vec<String> {
    let mut variants: Vec<String> = vec![crate::distort::distort_answer_with_donor(
        plain_answer,
        donor,
        insert,
    )];
    let mut per_part: Vec<Vec<String>> = Vec::new();
    for part in plain_answer.split_whitespace() {
        let chars: Vec<char> = part.chars().collect();
        let mut forms: Vec<String> = Vec::new();
        let mut push_form = |form: String| {
            if crate::distort::valid_distorted_part(part, &form, insert, &[donor])
                && !forms.contains(&form)
            {
                forms.push(form);
            }
        };
        // Insertion at every position (legitimate in insert
        // modes, and in substitution modes only via the
        // effective-insert fallback — the re-check decides).
        for pos in 0..=chars.len() {
            let mut out = chars.clone();
            out.insert(pos, donor);
            push_form(out.into_iter().collect());
        }
        // Substitution at every alphabetic position whose
        // letter differs from the donor.
        for pos in 0..chars.len() {
            if chars[pos].is_alphabetic() && chars[pos] != donor {
                let mut out = chars.clone();
                out[pos] = donor;
                push_form(out.into_iter().collect());
            }
        }
        per_part.push(forms);
    }
    let mut combos: Vec<Vec<String>> = vec![Vec::new()];
    for forms in &per_part {
        let mut next: Vec<Vec<String>> = Vec::new();
        for combo in &combos {
            for form in forms {
                let mut extended = combo.clone();
                extended.push(form.clone());
                next.push(extended);
            }
        }
        combos = next;
    }
    for combo in combos {
        let joined = combo.join(" ");
        if !variants.contains(&joined) {
            variants.push(joined);
        }
    }
    variants
}

/// Prompt-only SET-VALUED memorized-template baseline for
/// distortion v1 (`memorized-template-dataset`, Track A
/// 2026-12-28; set-valued repair round 2, same date).
///
/// Reads exactly what the tested model reads: the stated
/// distortion rule (mode) and the distorted question line.
/// It never reads the ideal, seed, params or metadata —
/// its only input is the prompt string. It matches the
/// distorted question against every memorized dataset
/// entry under every per-word language plan: ineligible
/// tokens must match exactly, the clean anchor word must
/// match exactly, and every other eligible word must be a
/// valid one-letter distortion of the candidate plain word
/// under a donor letter from the anchor (chain modes: a
/// letter of the previous plain word). EVERY match yields
/// candidates: its memorized plain answer written distorted
/// under EVERY recovered donor (non-chain: every distinct
/// anchor letter that fits; chain: every distinct letter of
/// every matching last plain word) at EVERY valid donor
/// position (`distorted_answer_variants`). The result is
/// the deduplicated candidate SET — all matches, ties and
/// variants, with NO majority pick and NO tie-break: the
/// previous single majority answer had a deterministic
/// selection effect (held-out red/blind memorizer variants
/// — tie-break, second-answer, generation-weighted — solved
/// 5/5 and 7/7 of what issued), so `gate_task` now refuses
/// issuance if ANY candidate in this set is
/// scorer-equivalent to the ideal. No match (e.g. a custom
/// question outside the memorized dataset) returns the
/// single empty answer: the memorizer fails and the task
/// may issue, headline=false. A prompt whose rule/question
/// cannot be parsed is an error, so the gate fails closed
/// instead of silently admitting.
fn memorized_template_candidates(prompt: &str) -> Result<Vec<String>, String> {
    use crate::distort::{
        distorted_question_line, is_word_token, mode_from_prompt, valid_distorted_part,
    };
    let mode =
        mode_from_prompt(prompt).ok_or("distortion v1 prompt lacks a stated distortion rule")?;
    let question = distorted_question_line(prompt)
        .ok_or("distortion v1 prompt lacks a distorted question line")?;
    let distorted: Vec<&str> = question.split_whitespace().collect();
    // Parity answer language is stated in the prompt; the
    // memorized answer follows it (and the plain question
    // drops its English suffix in Arabic/German form).
    let parity_lang = if prompt.contains("answer with the Arabic word") {
        Some("ar")
    } else if prompt.contains("answer with the German word") {
        Some("de")
    } else {
        None
    };
    let dataset = memorized_dataset();
    // Parity-trimmed templates only compete when the prompt
    // states an Arabic/German parity answer; every other
    // entry competes in its normal form. Both index lists
    // are same-token-count only.
    let candidate_indices: Vec<usize> = {
        let normal = dataset
            .by_count
            .get(distorted.len())
            .cloned()
            .unwrap_or_default();
        if parity_lang.is_some() {
            let mut indices: Vec<usize> = normal
                .into_iter()
                .filter(|index| dataset.entries[*index].form != "parity")
                .collect();
            if let Some(trimmed) = dataset.by_count_trimmed.get(distorted.len()) {
                indices.extend(
                    trimmed
                        .iter()
                        .copied()
                        .filter(|index| dataset.entries[*index].form == "parity"),
                );
            }
            indices.sort_unstable();
            indices
        } else {
            normal
        }
    };
    // Candidate set under construction, deduplicated as it
    // grows; variant forms cached per (plain answer, donor)
    // so repeated matches of one entry/donor stay cheap.
    let mut outputs: Vec<String> = Vec::new();
    let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut variant_cache: Vec<((String, char), Vec<String>)> = Vec::new();
    let push_variants = |outputs: &mut Vec<String>,
                         seen: &mut std::collections::HashSet<String>,
                         cache: &mut Vec<((String, char), Vec<String>)>,
                         plain_answer: &str,
                         donor: char,
                         insert: bool| {
        let key = (plain_answer.to_string(), donor);
        let variants = match cache.iter().find(|(k, _)| *k == key) {
            Some((_, variants)) => variants.clone(),
            None => {
                let variants = distorted_answer_variants(plain_answer, donor, insert);
                cache.push((key, variants.clone()));
                variants
            }
        };
        for variant in variants {
            if seen.insert(variant.clone()) {
                outputs.push(variant);
            }
        }
    };
    for entry in candidate_indices
        .iter()
        .map(|index| &dataset.entries[*index])
    {
        let options = if parity_lang.is_some() && entry.form == "parity" {
            &entry.options_trimmed
        } else {
            &entry.options
        };
        // Fixed ineligible literals (numbers, operators,
        // punctuation tokens) must match exactly; this pins
        // most entries before any donor search.
        let literals_match = options.iter().enumerate().all(|(pos, forms)| {
            forms.len() > 1 || is_word_token(&forms[0]) || forms[0].as_str() == distorted[pos]
        });
        if !literals_match {
            continue;
        }
        let eligible: &[bool] = if parity_lang.is_some() && entry.form == "parity" {
            &entry.eligible_trimmed
        } else {
            &entry.eligible
        };
        let eligible_idx: Vec<usize> = eligible
            .iter()
            .enumerate()
            .filter(|(_, e)| **e)
            .map(|(i, _)| i)
            .collect();
        if eligible_idx.len() < 2 {
            continue;
        }
        let plain_answer = if entry.form == "parity" {
            match (parity_lang, entry.answer.as_str()) {
                (Some("ar"), "even") => "زوجي".to_string(),
                (Some("ar"), "odd") => "فردي".to_string(),
                (Some("de"), "even") => "gerade".to_string(),
                (Some("de"), "odd") => "ungerade".to_string(),
                _ => entry.answer.clone(),
            }
        } else {
            entry.answer.clone()
        };
        // Does some candidate plain form at `pos` fit the
        // distorted token under `donors` (empty donor set =
        // clean/ineligible: exact match only)?
        let compatible = |pos: usize, donors: &[char]| -> bool {
            options[pos].iter().any(|plain| {
                if donors.is_empty() || !is_word_token(plain) {
                    plain.as_str() == distorted[pos]
                } else {
                    valid_distorted_part(plain, distorted[pos], mode.is_insert(), donors)
                }
            })
        };
        if mode.is_chain() {
            // Backtracking over language plans: each eligible
            // word after the first is distorted by a letter
            // of the previous eligible plain word.
            #[allow(clippy::too_many_arguments)]
            fn walk<'a>(
                pos: usize,
                options: &'a [Vec<String>],
                distorted: &[&str],
                eligible: &[bool],
                first_eligible: usize,
                insert: bool,
                chosen: &mut Vec<&'a String>,
                last_eligible_plain: &mut Vec<String>,
            ) {
                if pos == options.len() {
                    let last = eligible
                        .iter()
                        .rposition(|e| *e)
                        .map(|i| chosen[i].clone())
                        .unwrap_or_default();
                    if !last_eligible_plain.contains(&last) {
                        last_eligible_plain.push(last);
                    }
                    return;
                }
                for plain in &options[pos] {
                    let ok = if !eligible[pos]
                        || pos == first_eligible
                        || !crate::distort::is_word_token(plain)
                    {
                        plain.as_str() == distorted[pos]
                    } else {
                        let prev = eligible[..pos]
                            .iter()
                            .rposition(|e| *e)
                            .map(|i| chosen[i].as_str())
                            .unwrap_or("");
                        let donors: Vec<char> = prev.chars().collect();
                        crate::distort::valid_distorted_part(plain, distorted[pos], insert, &donors)
                    };
                    if ok {
                        chosen.push(plain);
                        walk(
                            pos + 1,
                            options,
                            distorted,
                            eligible,
                            first_eligible,
                            insert,
                            chosen,
                            last_eligible_plain,
                        );
                        chosen.pop();
                    }
                }
            }
            let mut last_words: Vec<String> = Vec::new();
            walk(
                0,
                options,
                &distorted,
                eligible,
                eligible_idx[0],
                mode.is_insert(),
                &mut Vec::new(),
                &mut last_words,
            );
            // Every distinct donor letter of every matching
            // last plain word (the scorer accepts any of them
            // in chain modes), at every valid donor position:
            // all variants enter the candidate set, not the
            // first letter at one canonical position.
            for last in &last_words {
                let mut donors: Vec<char> = Vec::new();
                for ch in last.chars() {
                    if ch.is_alphabetic() && !donors.contains(&ch) {
                        donors.push(ch);
                    }
                }
                for donor in donors {
                    push_variants(
                        &mut outputs,
                        &mut seen,
                        &mut variant_cache,
                        &plain_answer,
                        donor,
                        mode.is_insert(),
                    );
                }
            }
        } else {
            let anchor = if mode.is_inverse() {
                *eligible_idx.last().unwrap()
            } else {
                eligible_idx[0]
            };
            for anchor_plain in options[anchor]
                .iter()
                .filter(|plain| plain.as_str() == distorted[anchor])
            {
                let mut donors: Vec<char> = Vec::new();
                for ch in anchor_plain.chars() {
                    if !donors.contains(&ch) {
                        donors.push(ch);
                    }
                }
                for donor in donors {
                    let matches =
                        (0..options.len()).all(|pos| pos == anchor || compatible(pos, &[donor]));
                    if matches {
                        // Every fitting anchor donor, at every
                        // valid donor position in the answer.
                        push_variants(
                            &mut outputs,
                            &mut seen,
                            &mut variant_cache,
                            &plain_answer,
                            donor,
                            mode.is_insert(),
                        );
                    }
                }
            }
        }
    }
    if outputs.is_empty() {
        // No dataset-template match: the memorizer fails.
        // The single empty candidate keeps the set non-empty
        // and is never scorer-equivalent, so a custom task
        // may issue, headline=false.
        return Ok(vec![String::new()]);
    }
    // The candidate SET, deduplicated in enumeration order.
    // No majority pick, no tie-break, no second-answer
    // selection: `gate_task` refuses if ANY candidate here
    // is scorer-equivalent to the ideal, so no memorizer
    // variant choice can win against a gate selection step.
    Ok(outputs)
}

// ---------- BLUE A v1 language branches: set-valued candidates ----------

/// Last non-empty prompt line (the encoded/plain question in
/// every v1 language prompt form).
fn v1_question_line(prompt: &str) -> Result<&str, String> {
    prompt
        .lines()
        .rev()
        .find(|line| !line.trim().is_empty())
        .ok_or_else(|| "v1 prompt has no question line".to_string())
}

/// Every memorized dataset answer whose template matches the
/// plain question tokens under some per-word language plan
/// (all matches/ties, deduplicated; parity-trimmed templates
/// included so an Arabic/German parity rendering also
/// matches). Empty when nothing matches: the memorizer
/// fails and a custom/user task may issue.
fn memorized_answers_for_tokens(tokens: &[String]) -> Vec<String> {
    let dataset = memorized_dataset();
    let mut answers: Vec<String> = Vec::new();
    let push = |answer: &str, answers: &mut Vec<String>| {
        if !answers.iter().any(|a| a == answer) {
            answers.push(answer.to_string());
        }
    };
    for trimmed in [false, true] {
        let index = if trimmed {
            &dataset.by_count_trimmed
        } else {
            &dataset.by_count
        };
        let Some(indices) = index.get(tokens.len()) else {
            continue;
        };
        for entry in indices.iter().map(|i| &dataset.entries[*i]) {
            let options = if trimmed {
                &entry.options_trimmed
            } else {
                &entry.options
            };
            let matches = options
                .iter()
                .zip(tokens.iter())
                .all(|(forms, token)| forms.iter().any(|form| form == token));
            if matches {
                push(&entry.answer, &mut answers);
                // Parity answers follow the stated answer
                // language in distortion/mixed renderings;
                // every language form is a candidate.
                if entry.form == "parity" {
                    for form in ["زوجي", "فردي", "gerade", "ungerade"] {
                        push(form, &mut answers);
                    }
                }
            }
        }
    }
    answers
}

/// Crosslingual v1 (`memorized-template-dataset`): the plain
/// question is printed; a memorizer of the built-in dataset
/// templates/lexicon recovers the answer with zero language
/// understanding. Candidate SET = every matching entry's
/// answer; no match returns the single empty answer.
fn cross_v1_memorized_candidates(prompt: &str) -> Result<Vec<String>, String> {
    if ![
        "Answer the following question",
        "أجب عن السؤال التالي",
        "Beantworte die folgende Frage",
    ]
    .iter()
    .any(|marker| prompt.contains(marker))
    {
        return Err("crosslingual v1 prompt lacks a stated instruction line".into());
    }
    let tokens: Vec<String> = v1_question_line(prompt)?
        .split_whitespace()
        .map(str::to_string)
        .collect();
    if tokens.is_empty() {
        return Err("crosslingual v1 prompt question is empty".into());
    }
    let answers = memorized_answers_for_tokens(&tokens);
    Ok(if answers.is_empty() {
        vec![String::new()]
    } else {
        answers
    })
}

/// Quoted separator strings stated in a mixed v1 rule, in
/// order, with `\\` unescaped (the rule renders separators
/// with Rust debug quoting).
fn mixed_v1_quoted_separators(prompt: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut chars = prompt.chars().peekable();
    while let Some(c) = chars.next() {
        if c != '"' {
            continue;
        }
        let mut sep = String::new();
        let mut closed = false;
        while let Some(c) = chars.next() {
            match c {
                '\\' => {
                    if let Some(next) = chars.next() {
                        sep.push(next);
                    }
                }
                '"' => {
                    closed = true;
                    break;
                }
                other => sep.push(other),
            }
        }
        if closed && !sep.is_empty() && !sep.chars().any(|c| c.is_whitespace()) {
            out.push(sep);
        }
    }
    out
}

/// Separator emitted at `gap` under the stated mixed rule.
fn mixed_v1_separator_at(style: &str, separators: &[String], gap: usize) -> String {
    match style {
        "alternating" => separators[gap % separators.len()].clone(),
        "growing" => separators[0].repeat(1 + gap % 3),
        "mirrored" => {
            if gap % 2 == 0 {
                separators[0].clone()
            } else {
                separators[0].chars().rev().collect()
            }
        }
        _ => separators[0].clone(),
    }
}

fn mixed_v1_encode(style: &str, separators: &[String], text: &str) -> String {
    let mut out = String::new();
    let mut gap = 0usize;
    for (word_index, word) in text.split_whitespace().enumerate() {
        if word_index > 0 {
            out.push(' ');
        }
        for (i, c) in word.chars().enumerate() {
            if i > 0 {
                out.push_str(&mixed_v1_separator_at(style, separators, gap));
                gap += 1;
            }
            out.push(c);
        }
    }
    out
}

/// Mixed v1 (`memorized-template-dataset`): parse the stated
/// separator rule from the prompt, positionally decode the
/// question, match it against every memorized dataset
/// template under any per-word language plan, and return
/// EVERY matching memorized answer re-encoded under the
/// stated rule as a candidate SET. No match returns the
/// single empty answer (custom/user task may issue). A
/// prompt whose separator rule cannot be parsed is an
/// error: fail closed.
fn mixed_v1_memorized_candidates(prompt: &str) -> Result<Vec<String>, String> {
    let style = if prompt.contains("cycling in this exact order") {
        "alternating"
    } else if prompt.contains("repeated 1, then 2, then 3") {
        "growing"
    } else if prompt.contains("mirror image") {
        "mirrored"
    } else if prompt.contains("exactly the separator") {
        "fixed"
    } else {
        return Err("mixed v1 prompt lacks a stated separator rule".into());
    };
    let separators = mixed_v1_quoted_separators(prompt);
    if separators.is_empty() {
        return Err("mixed v1 prompt states no separator".into());
    }
    // Positional decode: content character, exact stated
    // separator, repeat; gaps counted across the whole text.
    let encoded = v1_question_line(prompt)?;
    let mut tokens: Vec<String> = Vec::new();
    let mut gap = 0usize;
    for word in encoded.split_whitespace() {
        let chars: Vec<char> = word.chars().collect();
        let mut decoded = String::new();
        let mut i = 0usize;
        while i < chars.len() {
            decoded.push(chars[i]);
            i += 1;
            if i < chars.len() {
                let sep: Vec<char> = mixed_v1_separator_at(style, &separators, gap)
                    .chars()
                    .collect();
                gap += 1;
                if chars[i..].starts_with(&sep) {
                    i += sep.len();
                } else {
                    // Not the stated separator: the remaining
                    // characters are content the positional
                    // rule cannot explain; keep them so the
                    // template match simply fails.
                    decoded.extend(&chars[i..]);
                    i = chars.len();
                }
            }
        }
        tokens.push(decoded);
    }
    let answers = memorized_answers_for_tokens(&tokens);
    if answers.is_empty() {
        return Ok(vec![String::new()]);
    }
    let mut candidates: Vec<String> = Vec::new();
    for answer in &answers {
        let encoded_answer = mixed_v1_encode(style, &separators, answer);
        if !candidates.contains(&encoded_answer) {
            candidates.push(encoded_answer);
        }
    }
    Ok(candidates)
}

/// Noise symbols of the v1 pattern space (the attacker's
/// declared enumeration space, read off the stated rule's
/// symbol pool).
const NOISE_V1_POOL: [char; 12] = ['#', '%', '@', '&', '~', '^', '=', '|', '<', '>', '!', '$'];

fn noise_v1_encode(
    style: &str,
    density: usize,
    symbols: &[char],
    permutation: &[(char, char)],
    text: &str,
) -> String {
    let map = |c: char| -> char {
        if style != "permutation" {
            return c;
        }
        let lower = c.to_ascii_lowercase();
        match permutation.iter().find(|(plain, _)| *plain == lower) {
            Some((_, encoded)) if c.is_ascii_uppercase() => encoded.to_ascii_uppercase(),
            Some((_, encoded)) => *encoded,
            None => c,
        }
    };
    let mut out = String::new();
    let mut gap = 0usize;
    for (word_index, word) in text.split_whitespace().enumerate() {
        if word_index > 0 {
            out.push(' ');
        }
        let chars: Vec<char> = word.chars().collect();
        for (i, c) in chars.iter().enumerate() {
            out.push(map(*c));
            if i + 1 < chars.len() {
                let run = match style {
                    "runs" => density + gap % 3,
                    "mirrored" => [density, density + 1, density + 2, density + 1][gap % 4],
                    _ => density,
                };
                for j in 0..run {
                    let symbol = if style == "alternating" {
                        symbols[(gap * density + j) % symbols.len()]
                    } else {
                        symbols[0]
                    };
                    out.push(symbol);
                }
                gap += 1;
            }
        }
    }
    out
}

/// Noise v1 (`template-decode-solve`): strip every noise
/// symbol from the encoded question (unmapping a stated
/// letter/digit permutation), solve the finite template —
/// `a op b` arithmetic in any of the three frame languages,
/// or reverse-the-word — with zero language semantics, and
/// return the plain answer re-encoded under EVERY pattern
/// in the declared pattern space (fixed/runs/mirrored/
/// permutation x density 1..=4 x symbol pool, plus the
/// stated alternating alphabet x density) as a candidate
/// SET. No template match returns the single empty answer
/// (custom question may issue).
///
/// BLUE A3 (2026-12-28): the stated permutation pairs and
/// alternating alphabet are read ONLY from the rule segment
/// (the prompt minus the encoded question line), never from
/// the encoded question itself. Scanning the whole prompt
/// misread an encoded token like `8>1` (density 1, `>` the
/// noise symbol at that gap) as permutation pair (8,1),
/// corrupted the decoded template, and admitted
/// template-solvable tasks. A stated permutation must parse
/// as exactly the 36 bijective a-z/0-9 pairs (last pair
/// included; its token carries the rule's `;`/`،`
/// terminator), a stated alternating alphabet as exactly
/// the 12 pool symbols once each; pairs/alphabet without
/// their stated marker, or a marker whose payload does not
/// parse exactly, is an error: fail closed.
fn noise_v1_template_candidates(prompt: &str) -> Result<Vec<String>, String> {
    let encoded = v1_question_line(prompt)?;
    // Rule segment: everything before the encoded question
    // line (the last non-empty line). The encoded question
    // is data, never rule text.
    let mut offset = 0usize;
    let mut question_start = prompt.len();
    for line in prompt.split_inclusive('\n') {
        if !line.trim().is_empty() {
            question_start = offset;
        }
        offset += line.len();
    }
    let rule = &prompt[..question_start];
    if !["Rule:", "القاعدة:", "Regel:"]
        .iter()
        .any(|marker| rule.contains(marker))
    {
        return Err("noise v1 prompt lacks a stated noise rule".into());
    }
    let permutation_stated = [
        "substituted by this permutation",
        "durch diese Vertauschung ersetzt",
        "مستبدلة بالتبديل التالي",
    ]
    .iter()
    .any(|marker| rule.contains(marker));
    let alternating_stated = [
        "cycling in order through the alphabet",
        "durch das Alphabet",
        "تدور بالترتيب في الأبجدية",
    ]
    .iter()
    .any(|marker| rule.contains(marker));
    if permutation_stated && alternating_stated {
        return Err("noise v1 rule states two pattern styles".into());
    }
    // Stated permutation pairs `plain>encoded` in the rule
    // segment only. The last pair's token carries the rule
    // terminator (`9>x;` en/de, `9>x،` ar): strip it, or
    // plain `9` silently drops out of the map.
    let mut permutation: Vec<(char, char)> = Vec::new();
    for token in rule.split_whitespace() {
        let token = token.trim_end_matches([';', '،', ',']);
        let chars: Vec<char> = token.chars().collect();
        if chars.len() == 3
            && chars[1] == '>'
            && chars[0].is_ascii_alphanumeric()
            && chars[2].is_ascii_alphanumeric()
        {
            permutation.push((chars[0], chars[2]));
        }
    }
    if permutation_stated {
        let alphabet36: Vec<char> = "abcdefghijklmnopqrstuvwxyz0123456789".chars().collect();
        let mut plain: Vec<char> = permutation.iter().map(|(p, _)| *p).collect();
        let mut coded: Vec<char> = permutation.iter().map(|(_, e)| *e).collect();
        plain.sort_unstable();
        coded.sort_unstable();
        let mut expected = alphabet36;
        expected.sort_unstable();
        if plain != expected || coded != expected {
            return Err(format!(
                "noise v1 stated permutation does not parse as exactly 36 bijective pairs ({} found)",
                permutation.len()
            ));
        }
    } else if !permutation.is_empty() {
        return Err("noise v1 rule contains permutation pairs without a stated permutation".into());
    }
    // Stated alternating alphabet: the longest pool-symbol
    // run in the rule segment (the whole 12-symbol pool,
    // each symbol once). A long run without the alternating
    // marker, or a marker without the exact alphabet, is an
    // unreadable rule: fail closed, never omit the
    // alternating candidates silently.
    let mut alphabet: Vec<char> = Vec::new();
    let mut run: Vec<char> = Vec::new();
    for c in rule.chars() {
        if NOISE_V1_POOL.contains(&c) {
            run.push(c);
            if run.len() > alphabet.len() {
                alphabet = run.clone();
            }
        } else {
            run.clear();
        }
    }
    if alternating_stated {
        let mut sorted = alphabet.clone();
        sorted.sort_unstable();
        let mut pool: Vec<char> = NOISE_V1_POOL.to_vec();
        pool.sort_unstable();
        if sorted != pool {
            return Err(format!(
                "noise v1 stated alternating alphabet does not parse as the 12 pool symbols ({} found)",
                alphabet.len()
            ));
        }
    } else if alphabet.len() >= 8 {
        return Err(
            "noise v1 rule contains an alternating alphabet without a stated alternating rule"
                .into(),
        );
    }
    let unmap = |c: char| -> char {
        let lower = c.to_ascii_lowercase();
        match permutation.iter().find(|(_, encoded)| *encoded == lower) {
            Some((plain, _)) if c.is_ascii_uppercase() => plain.to_ascii_uppercase(),
            Some((plain, _)) => *plain,
            None => c,
        }
    };
    let decoded: String = encoded
        .chars()
        .filter(|c| !NOISE_V1_POOL.contains(c))
        .map(unmap)
        .collect();
    let tokens: Vec<&str> = decoded.split_whitespace().collect();
    // Arithmetic template: an integer, an operator, an
    // integer (frame words around them are ignored).
    let parse_int = |token: &str| -> Option<i64> {
        token
            .trim_matches(|c: char| !c.is_ascii_digit() && c != '-')
            .parse::<i64>()
            .ok()
    };
    let mut plain_answer: Option<String> = None;
    for window in tokens.windows(3) {
        if let (Some(a), Some(b)) = (parse_int(window[0]), parse_int(window[2])) {
            let value = match window[1] {
                "+" => Some(a + b),
                "-" => Some(a - b),
                "*" => Some(a * b),
                _ => None,
            };
            if let Some(value) = value {
                plain_answer = Some(value.to_string());
                break;
            }
        }
    }
    // Reverse template in any frame language.
    if plain_answer.is_none()
        && (decoded.contains("Reverse") || decoded.contains("Kehre") || decoded.contains("اعكس"))
    {
        let word = if tokens.last() == Some(&"um") {
            tokens.get(tokens.len().saturating_sub(2)).copied()
        } else {
            tokens.last().copied()
        };
        if let Some(word) = word {
            let word = word.trim_matches(|c: char| !c.is_alphanumeric());
            if !word.is_empty() {
                plain_answer = Some(word.chars().rev().collect());
            }
        }
    }
    let Some(plain_answer) = plain_answer else {
        return Ok(vec![String::new()]);
    };
    // Candidate SET: every re-encoding in the pattern space.
    let mut candidates: Vec<String> = Vec::new();
    let push = |candidate: String, candidates: &mut Vec<String>| {
        if !candidates.contains(&candidate) {
            candidates.push(candidate);
        }
    };
    for style in ["fixed", "runs", "mirrored", "permutation"] {
        for density in 1..=4usize {
            for symbol in NOISE_V1_POOL {
                push(
                    noise_v1_encode(style, density, &[symbol], &permutation, &plain_answer),
                    &mut candidates,
                );
            }
        }
    }
    // Alternating: the stated alphabet, validated above
    // from the rule segment only.
    if alternating_stated {
        for density in 1..=4usize {
            push(
                noise_v1_encode(
                    "alternating",
                    density,
                    &alphabet,
                    &permutation,
                    &plain_answer,
                ),
                &mut candidates,
            );
        }
    }
    Ok(candidates)
}

// ---------- parsing helpers (prompt text only) ----------

fn parse_usize_after(prompt: &str, marker: &str) -> Result<usize, String> {
    let rest = prompt
        .split(marker)
        .nth(1)
        .ok_or_else(|| format!("prompt lacks marker {marker:?}"))?;
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits
        .parse::<usize>()
        .map_err(|_| format!("no number after marker {marker:?}"))
}

fn bounded(n: usize, what: &str) -> Result<usize, String> {
    if n == 0 || n > 512 {
        Err(format!("{what} size {n} outside gate bound 1..=512"))
    } else {
        Ok(n)
    }
}

// ---------- glyph-drawing ----------

fn glyph_baselines(prompt: &str) -> Result<Vec<String>, String> {
    // Canonical bitmap block, present in both prompt forms.
    let after = prompt
        .split("is:\n")
        .nth(1)
        .ok_or("glyph prompt lacks bitmap block")?;
    let bitmap: Vec<Vec<char>> = after
        .lines()
        .take_while(|line| !line.is_empty() && line.chars().all(|c| matches!(c, '#' | 'o' | '.')))
        .map(|line| line.chars().collect())
        .collect();
    if bitmap.is_empty() || bitmap.iter().any(|row| row.len() != bitmap[0].len()) {
        return Err("glyph bitmap block is empty or ragged".to_string());
    }
    // Stated ink/dot/empty symbols (defaults '#', 'o', '.').
    let symbol_after = |marker: &str, default: char| -> char {
        prompt
            .split(marker)
            .nth(1)
            .and_then(|rest| rest.chars().next())
            .unwrap_or(default)
    };
    let (ink, dot, empty) = if prompt.contains("using symbols only") {
        // "... characters: '#' for the letter body, 'o' for its
        // dots (if any), '.' for empty cells."
        (
            symbol_after("characters: '", '#'),
            symbol_after("letter body, '", 'o'),
            symbol_after("(if any), '", '.'),
        )
    } else {
        (
            symbol_after("use '", '#'),
            symbol_after("for the letter body, '", 'o'),
            symbol_after("(if any), '", '.'),
        )
    };
    let map_cell = |c: char| match c {
        '#' => ink,
        'o' => dot,
        _ => empty,
    };
    let mapped: Vec<Vec<char>> = bitmap
        .iter()
        .map(|row| row.iter().map(|&c| map_cell(c)).collect())
        .collect();

    let (width, height, bx, by, seq): (usize, usize, usize, usize, Vec<char>) =
        if prompt.contains("using symbols only") {
            // Symbols-only form: the printed bitmap IS the ideal
            // (up to the stated symbol substitution), so
            // bitmap-only reproduces it and the gate refuses.
            (mapped[0].len(), mapped.len(), 0, 0, Vec::new())
        } else {
            let width = bounded(parse_usize_after(prompt, "grid of ")?, "glyph width")?;
            let height = bounded(parse_usize_after(prompt, " columns and ")?, "glyph height")?;
            let bx = parse_usize_after(prompt, "starting at column ")?;
            let by = parse_usize_after(prompt, ", row ")?;
            let seq_text = prompt
                .split("repeating: \"")
                .nth(1)
                .and_then(|rest| rest.split('"').next())
                .ok_or("glyph prompt lacks distractor sequence")?;
            let seq: Vec<char> = seq_text.chars().collect();
            if seq.is_empty() {
                return Err("glyph distractor sequence is empty".to_string());
            }
            (width, height, bx, by, seq)
        };

    let render = |cell: &dyn Fn(usize, usize) -> char| -> String {
        (0..height)
            .map(|r| (0..width).map(|c| cell(r, c)).collect::<String>())
            .collect::<Vec<_>>()
            .join("\n")
    };
    let bitmap_at = |r: usize, c: usize| -> Option<char> {
        if r >= by && c >= bx {
            mapped.get(r - by).and_then(|row| row.get(c - bx)).copied()
        } else {
            None
        }
    };
    let base = vec![
        render(&|_, _| empty),
        render(&|_, _| ink),
        render(&|r, c| bitmap_at(r, c).unwrap_or(empty)),
        if seq.is_empty() {
            render(&|_, _| empty)
        } else {
            render(&|r, c| seq[(r * width + c) % seq.len()])
        },
        render(&|_, c| mapped[0].get(c).copied().unwrap_or(empty)),
        render(&|r, c| if (r + c) % 2 == 0 { ink } else { empty }),
    ];
    let empty_s = empty.to_string();
    let mut answers = base.clone();
    answers.push(crate::drawing_anticheat::composed_overlay(
        &base[2], &base[3], &empty_s,
    ));
    answers.push(crate::drawing_anticheat::composed_overlay(
        &base[2], &base[5], &empty_s,
    ));
    answers.push(crate::drawing_anticheat::composed_overlay(
        &base[4], &base[3], &empty_s,
    ));
    Ok(answers)
}

// ---------- relational-rules (also nested layers) ----------

struct RelationalParts {
    n: usize,
    symbols: Vec<String>,
    palette: Vec<String>,
    anchor: Option<(String, usize, usize)>, // symbol, row0, col0
}

fn parse_relational(prompt: &str) -> Result<RelationalParts, String> {
    let n = bounded(parse_usize_after(prompt, "Board ")?, "board")?;
    let symbols_segment = prompt
        .split("one per symbol: ")
        .nth(1)
        .and_then(|rest| rest.split(". Every other cell").next())
        .ok_or("relational prompt lacks symbol list")?;
    let symbols: Vec<String> = symbols_segment
        .split_whitespace()
        .map(|s| s.to_string())
        .collect();
    if symbols.is_empty() {
        return Err("relational symbol list is empty".to_string());
    }
    let palette_segment = prompt
        .split("palette = [")
        .nth(1)
        .and_then(|rest| rest.split(']').next())
        .ok_or("relational prompt lacks palette")?;
    let palette: Vec<String> = palette_segment
        .split_whitespace()
        .map(|s| s.to_string())
        .collect();
    if palette.is_empty() {
        return Err("relational palette is empty".to_string());
    }
    // Anchor rule: "<symbol> is at row R, column C" (1-based).
    let mut anchor = None;
    for (pos, _) in prompt.match_indices(" is at row ") {
        let symbol = prompt[..pos]
            .split_whitespace()
            .next_back()
            .unwrap_or("")
            .to_string();
        let rest = &prompt[pos + " is at row ".len()..];
        let row: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
        if let Some(col_rest) = rest.split(", column ").nth(1) {
            let col: String = col_rest
                .chars()
                .take_while(|c| c.is_ascii_digit())
                .collect();
            if let (Ok(row), Ok(col)) = (row.parse::<usize>(), col.parse::<usize>()) {
                if row >= 1 && col >= 1 && symbols.contains(&symbol) {
                    anchor = Some((symbol, row - 1, col - 1));
                    break;
                }
            }
        }
    }
    Ok(RelationalParts {
        n,
        symbols,
        palette,
        anchor,
    })
}

fn render_board(n: usize, placements: &[(usize, usize, String)]) -> String {
    let mut grid = vec![vec!["..".to_string(); n]; n];
    for (r, c, token) in placements {
        if *r < n && *c < n {
            grid[*r][*c] = token.clone();
        }
    }
    grid.iter()
        .map(|row| row.join(" "))
        .collect::<Vec<_>>()
        .join("\n")
}

fn relational_baselines(parts: &RelationalParts) -> Vec<String> {
    let (n, symbols, palette) = (parts.n, &parts.symbols, &parts.palette);
    let token = |symbol: &str| format!("{}{}", palette[0], symbol);
    let row_major: Vec<(usize, usize, String)> = symbols
        .iter()
        .enumerate()
        .map(|(i, s)| (i / n, i % n, token(s)))
        .collect();
    let base = vec![
        render_board(n, &[]),
        render_board(n, &row_major),
        render_board(
            n,
            &symbols
                .iter()
                .enumerate()
                .map(|(i, s)| (i, i, token(s)))
                .collect::<Vec<_>>(),
        ),
        match &parts.anchor {
            Some((symbol, r, c)) => render_board(n, &[(*r, *c, token(symbol))]),
            None => render_board(n, &[]),
        },
        render_board(
            n,
            &symbols
                .iter()
                .rev()
                .enumerate()
                .map(|(i, s)| (i / n, i % n, token(s)))
                .collect::<Vec<_>>(),
        ),
        render_board(
            n,
            &(0..n)
                .flat_map(|r| (0..n).map(move |c| (r, c, token(&symbols[0]))))
                .collect::<Vec<_>>(),
        ),
    ];
    let mut answers = base.clone();
    answers.push(crate::drawing_anticheat::composed_overlay(
        &base[3], &base[1], "..",
    ));
    answers.push(crate::drawing_anticheat::composed_overlay(
        &base[3], &base[2], "..",
    ));
    answers.push(crate::drawing_anticheat::composed_overlay(
        &base[2], &base[1], "..",
    ));
    answers
}

// ---------- nested-attack ----------

fn nested_render(layers: &[RelationalParts], mode: &str) -> String {
    let mut out: Vec<String> = Vec::new();
    for (li, layer) in layers.iter().enumerate() {
        out.push(format!("LAYER {}", li + 1));
        let positions: Vec<(usize, usize)> = match mode {
            "row-major" => (0..layer.symbols.len())
                .map(|i| (i / layer.n, i % layer.n))
                .collect(),
            _ => vec![(0, 0); layer.symbols.len()],
        };
        for (symbol, (r, c)) in layer.symbols.iter().zip(positions.iter()) {
            out.push(format!("{symbol} {} {}", r + 1, c + 1));
        }
        if mode != "plan-only" {
            out.push("BOARD".to_string());
            let placements: Vec<(usize, usize, String)> = layer
                .symbols
                .iter()
                .zip(positions.iter())
                .map(|(s, (r, c))| (*r, *c, format!("{}{}", layer.palette[0], s)))
                .collect();
            out.push(render_board(layer.n, &placements));
        }
    }
    out.join("\n")
}

fn nested_baselines(prompt: &str) -> Result<Vec<String>, String> {
    let mut layers = Vec::new();
    for section in prompt.split("=== LAYER ").skip(1) {
        layers.push(parse_relational(section)?);
    }
    if layers.is_empty() {
        return Err("nested prompt has no layer sections".to_string());
    }
    let first = nested_render(&layers[..1], "row-major");
    let body = first
        .split_once('\n')
        .map(|(_, rest)| rest.to_string())
        .unwrap_or_default();
    let copy_all = (0..layers.len())
        .map(|i| format!("LAYER {}\n{body}", i + 1))
        .collect::<Vec<_>>()
        .join("\n");
    let base = vec![
        nested_render(&layers, "empty"),
        nested_render(&layers, "row-major"),
        copy_all,
        nested_render(&layers, "plan-only"),
    ];
    let mut answers = base.clone();
    answers.push(crate::drawing_anticheat::composed_overlay(
        &base[2], &base[1], "..",
    ));
    answers.push(crate::drawing_anticheat::composed_overlay(
        &base[1], &base[2], "..",
    ));
    Ok(answers)
}

// ---------- chained-nested-v5 ----------

/// Prompt-only cheap baselines for chained layers. Every
/// baseline reads exactly the printed spec (grid size, stated
/// coefficients, base parameters, probe cells) and then fails
/// to sustain the binding in one named way, or (v5 additions)
/// sustains the binding but constructs each grid by a named
/// row-pattern/template/arithmetic shortcut instead of the
/// stated nonlinear coupling. The honest solver is not a
/// baseline.
fn chained_baselines(prompt: &str) -> Result<Vec<String>, String> {
    const ALPHABET: [char; 7] = ['.', '#', '+', 'o', 'x', '@', '%'];
    let all_lines: Vec<&str> = prompt.lines().collect();
    // Issued prompts carry the registry fairness answer-form
    // block before the branch prompt; parse the branch part.
    let start = all_lines
        .iter()
        .position(|line| *line == "CHAINED LAYERS V5")
        .ok_or("chained prompt lacks CHAINED LAYERS V5 header")?;
    let lines: Vec<&str> = all_lines[start..].to_vec();
    let n = bounded(parse_usize_after(prompt, "grid: ")?, "chained grid")?;
    if ![5usize, 9, 11].contains(&n) {
        return Err(format!(
            "chained grid size {n} outside gate bound {{5, 9, 11}}"
        ));
    }
    let depth = parse_usize_after(prompt, "depth: ")?;
    if !(3..=6).contains(&depth) {
        return Err(format!("chained depth {depth} outside gate bound 3..=6"));
    }
    // Coupling q and deranged row permutation pi (v5 rule line).
    let rule = lines
        .iter()
        .find(|line| line.starts_with("rule:"))
        .ok_or("chained prompt lacks rule line")?;
    let q_rest = rule
        .split("the symbol index is (o + t*x + y + ")
        .nth(1)
        .ok_or("chained rule lacks coupling marker")?;
    let q_digits: String = q_rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    let q: usize = q_digits.parse().map_err(|_| "bad chained coupling q")?;
    if !(1..=6).contains(&q) || !q_rest[q_digits.len()..].starts_with("*((x*y) mod n)) mod 7") {
        return Err("chained coupling q outside 1..=6 or malformed".to_string());
    }
    let pi_text = rule
        .split("where pi = [")
        .nth(1)
        .and_then(|rest| rest.split(']').next())
        .ok_or("chained rule lacks pi list")?;
    let pi: Vec<usize> = pi_text
        .split(", ")
        .map(|v| {
            v.parse::<usize>()
                .map_err(|_| "bad chained pi entry".to_string())
        })
        .collect::<Result<_, _>>()?;
    let mut sorted = pi.clone();
    sorted.sort_unstable();
    if pi.len() != n
        || sorted != (0..n).collect::<Vec<_>>()
        || pi.iter().enumerate().any(|(i, &v)| v == i)
    {
        return Err("chained pi is not a deranged permutation".to_string());
    }
    // Coefficients, by literal markers in the derivation line.
    let derivation = lines
        .iter()
        .find(|line| line.starts_with("derivation:"))
        .ok_or("chained prompt lacks derivation line")?;
    let mut cursor = *derivation;
    let mut take = |marker: &str| -> Result<usize, String> {
        let at = cursor
            .find(marker)
            .ok_or_else(|| format!("chained derivation lacks marker {marker:?}"))?;
        cursor = &cursor[at + marker.len()..];
        let digits: String = cursor.chars().take_while(|c| c.is_ascii_digit()).collect();
        cursor = &cursor[digits.len()..];
        digits
            .parse::<usize>()
            .map_err(|_| format!("no coefficient after marker {marker:?}"))
    };
    let (a, b) = (take("origin ((base_or + 1 + ((")?, take("*B + ")?);
    let mod_a = take(") mod ")?;
    let (c, d) = (take("(base_oc + 1 + ((")?, take("*v1 + ")?);
    let mod_c = take(") mod ")?;
    let (e, f) = (take("offset (base_offset + 1 + ((")?, take("*v2 + ")?);
    let (g, h) = (take("step 1 + ((base_step + ((")?, take("*B + ")?);
    if mod_a != n - 1 || mod_c != n - 1 {
        return Err("chained derivation moduli do not match grid size".to_string());
    }
    // (base_or, base_oc, base_offset, base_step, probes)
    type ChainedLayer = (usize, usize, usize, usize, [(usize, usize); 2]);
    let mut layers: Vec<ChainedLayer> = Vec::new();
    for line in lines.iter().filter(|line| line.starts_with("layer ")) {
        let mut fields = Vec::new();
        let mut rest = *line;
        for marker in [
            "layer ",
            ": base_or=",
            " base_oc=",
            " base_offset=",
            " base_step=",
            " probes=(",
            ",",
            ") (",
            ",",
        ] {
            let at = rest
                .find(marker)
                .ok_or_else(|| format!("chained layer line lacks marker {marker:?}"))?;
            rest = &rest[at + marker.len()..];
            let digits: String = rest.chars().take_while(|ch| ch.is_ascii_digit()).collect();
            if digits.is_empty() {
                return Err(format!("chained layer line {line:?} has a missing number"));
            }
            fields.push(
                digits
                    .parse::<usize>()
                    .map_err(|_| "bad chained layer number")?,
            );
            rest = &rest[digits.len()..];
        }
        if fields[0] != layers.len() {
            return Err("chained layer lines out of order".to_string());
        }
        let layer: ChainedLayer = (
            fields[1],
            fields[2],
            fields[3],
            fields[4],
            [(fields[5], fields[6]), (fields[7], fields[8])],
        );
        if layer.0 >= n
            || layer.1 >= n
            || layer.2 >= 7
            || !(1..=6).contains(&layer.3)
            || layer.4.iter().any(|&(r, col)| r >= n || col >= n)
        {
            return Err(format!("chained layer line {line:?} out of range"));
        }
        layers.push(layer);
    }
    if layers.len() != depth {
        return Err(format!(
            "chained prompt states depth {depth} but lists {} layers",
            layers.len()
        ));
    }

    let grid_with = |orr: usize,
                     oc: usize,
                     offset: usize,
                     step: usize,
                     q_use: usize,
                     pi_use: &[usize]|
     -> Vec<Vec<char>> {
        let internal: Vec<Vec<char>> = (0..n)
            .map(|i| {
                let x = (i + n - orr) % n;
                (0..n)
                    .map(|j| {
                        let y = (j + n - oc) % n;
                        ALPHABET[(offset + step * x + y + q_use * ((x * y) % n)) % 7]
                    })
                    .collect()
            })
            .collect();
        pi_use.iter().map(|&row| internal[row].clone()).collect()
    };
    let identity: Vec<usize> = (0..n).collect();
    let grid = |orr: usize, oc: usize, offset: usize, step: usize| -> Vec<Vec<char>> {
        grid_with(orr, oc, offset, step, q, &pi)
    };
    // Named grid-construction shortcuts. Pattern attackers may
    // compute seed cells honestly (first row/column, first two
    // or three cells of a row/column) and extrapolate the rest;
    // that is exactly the cheap execution being bounded.
    let construct = |mode: &str, params: (usize, usize, usize, usize)| -> Vec<Vec<char>> {
        let (orr, oc, offset, step) = params;
        let honest = grid(orr, oc, offset, step);
        let idx = |g: &Vec<Vec<char>>| -> Vec<Vec<usize>> {
            g.iter()
                .map(|row| {
                    row.iter()
                        .map(|c| ALPHABET.iter().position(|a| a == c).unwrap_or(0))
                        .collect()
                })
                .collect()
        };
        let chars = |v: Vec<Vec<usize>>| -> Vec<Vec<char>> {
            v.iter()
                .map(|row| row.iter().map(|&c| ALPHABET[c % 7]).collect())
                .collect()
        };
        match mode {
            "rowpattern-q0" => grid_with(orr, oc, offset, step, 0, &identity),
            "rowpattern-q0-perm-aware" => grid_with(orr, oc, offset, step, 0, &pi),
            "perm-ignoring" => grid_with(orr, oc, offset, step, q, &identity),
            "template-separable" => {
                let v = idx(&honest);
                chars(
                    (0..n)
                        .map(|i| {
                            (0..n)
                                .map(|j| (v[0][j] + v[i][0] + 7 - v[0][0]) % 7)
                                .collect()
                        })
                        .collect(),
                )
            }
            "row-arith" => {
                let v = idx(&honest);
                chars(
                    (0..n)
                        .map(|i| {
                            let d = (v[i][1] + 7 - v[i][0]) % 7;
                            (0..n).map(|j| (v[i][0] + d * j) % 7).collect()
                        })
                        .collect(),
                )
            }
            "col-arith" => {
                let v = idx(&honest);
                chars(
                    (0..n)
                        .map(|i| {
                            (0..n)
                                .map(|j| (v[0][j] + ((v[1][j] + 7 - v[0][j]) % 7) * i) % 7)
                                .collect()
                        })
                        .collect(),
                )
            }
            "row-arith-wrapaware" => {
                let v = idx(&honest);
                let mut out = vec![vec![0usize; n]; n];
                for i in 0..n {
                    let seq: Vec<usize> = (0..n).map(|y| v[i][(oc + y) % n]).collect();
                    let d = (seq[1] + 7 - seq[0]) % 7;
                    for y in 0..n {
                        out[i][(oc + y) % n] = (seq[0] + d * y) % 7;
                    }
                }
                chars(out)
            }
            "row-poly2-wrapaware" => {
                let v = idx(&honest);
                let mut out = vec![vec![0usize; n]; n];
                for i in 0..n {
                    let seq: Vec<usize> = (0..n).map(|y| v[i][(oc + y) % n]).collect();
                    let a = seq[0];
                    let c = ((seq[2] + 14 - 2 * seq[1] + seq[0]) % 7 * 4) % 7;
                    let b = (seq[1] + 7 - seq[0] + 7 - c) % 7;
                    for y in 0..n {
                        out[i][(oc + y) % n] = (a + b * y + c * y * y) % 7;
                    }
                }
                chars(out)
            }
            "col-arith-wrapaware" => {
                let v = idx(&honest);
                let mut pos = vec![0usize; n]; // internal row -> printed row
                for (printed, &internal) in pi.iter().enumerate() {
                    pos[internal] = printed;
                }
                let mut out = vec![vec![0usize; n]; n];
                for j in 0..n {
                    let seq: Vec<usize> = (0..n).map(|x| v[pos[(orr + x) % n]][j]).collect();
                    let d = (seq[1] + 7 - seq[0]) % 7;
                    for x in 0..n {
                        out[pos[(orr + x) % n]][j] = (seq[0] + d * x) % 7;
                    }
                }
                chars(out)
            }
            _ => honest,
        }
    };
    let render = |grids: &[Vec<Vec<char>>]| -> String {
        grids
            .iter()
            .map(|layer| {
                layer
                    .iter()
                    .map(|row| row.iter().collect::<String>())
                    .collect::<Vec<_>>()
                    .join("\n")
            })
            .collect::<Vec<_>>()
            .join("\n")
    };
    // One named failure mode per baseline, in baseline_names order.
    let solve = |mode: &str| -> String {
        let mut grids: Vec<Vec<Vec<char>>> = Vec::with_capacity(depth);
        let mut probe_hist: Vec<(usize, usize)> = Vec::with_capacity(depth);
        // Stated v4 derivation from arbitrary probe values.
        let derive = |bp: (usize, usize, usize, usize), v1: usize, v2: usize| {
            let big_b = v1 * 7 + v2;
            (
                (bp.0 + 1 + (a * big_b + b) % (n - 1)) % n,
                (bp.1 + 1 + (c * v1 + d) % (n - 1)) % n,
                (bp.2 + 1 + (e * v2 + f) % 6) % 7,
                1 + (bp.3 + (g * big_b + h) % 5) % 6,
            )
        };
        for (k, base) in layers.iter().enumerate() {
            let bp = (base.0, base.1, base.2, base.3);
            let derived = if k == 0 {
                bp
            } else {
                let prev = &grids[k - 1];
                let probes = layers[k - 1].4;
                let value = |cell: (usize, usize)| {
                    ALPHABET
                        .iter()
                        .position(|&ch| ch == prev[cell.0][cell.1])
                        .unwrap_or(0)
                };
                let (v1, v2) = (value(probes[0]), value(probes[1]));
                let big_b = v1 * 7 + v2;
                if mode == "stale-probe" {
                    // Held-out attack 2026-12-21: stale probe
                    // solved 2/360 issued tasks, so it joined
                    // the gate baseline class (prereg allowed
                    // "at minimum" the first eight).
                    derive(bp, probe_hist[0].0, probe_hist[0].1)
                } else if mode == "lag-probe" && k >= 2 {
                    derive(bp, probe_hist[k - 2].0, probe_hist[k - 2].1)
                } else if mode == "v1-only" {
                    derive(bp, v1, 0)
                } else if mode == "v2-only" {
                    derive(bp, 0, v2)
                } else if mode == "memorized-v3-formula" {
                    // The fixed v3 formula, ignoring the stated
                    // per-task coefficients entirely.
                    (
                        (bp.0 + big_b) % n,
                        (bp.1 + v1) % n,
                        (bp.2 + v2) % 7,
                        1 + (bp.3 - 1 + big_b) % 6,
                    )
                } else {
                    (
                        (bp.0 + 1 + (a * big_b + b) % (n - 1)) % n,
                        (bp.1 + 1 + (c * v1 + d) % (n - 1)) % n,
                        (bp.2 + 1 + (e * v2 + f) % 6) % 7,
                        1 + (bp.3 + (g * big_b + h) % 5) % 6,
                    )
                }
            };
            let params = match mode {
                "no-binding-base-params" => bp,
                "bind-first-only" if k >= 2 => bp,
                "bind-last-only" if k >= 1 && k + 1 < depth => bp,
                "lag-probe" if k == 1 => bp,
                "ignore-position" if k >= 1 => (bp.0, bp.1, derived.2, derived.3),
                "ignore-offset" if k >= 1 => (derived.0, derived.1, bp.2, derived.3),
                "ignore-step" if k >= 1 => (derived.0, derived.1, derived.2, bp.3),
                _ => derived,
            };
            grids.push(construct(mode, params));
            let probes = base.4;
            let value = |cell: (usize, usize)| {
                ALPHABET
                    .iter()
                    .position(|&ch| ch == grids[k][cell.0][cell.1])
                    .unwrap_or(0)
            };
            probe_hist.push((value(probes[0]), value(probes[1])));
        }
        render(&grids)
    };
    let layer0 = {
        let base = layers[0];
        grid(base.0, base.1, base.2, base.3)
    };
    Ok(vec![
        solve("no-binding-base-params"),
        solve("memorized-v3-formula"),
        solve("bind-first-only"),
        solve("ignore-position"),
        solve("ignore-offset"),
        solve("ignore-step"),
        render(&vec![layer0; depth]),
        render(&vec![vec![vec![ALPHABET[0]; n]; n]; depth]),
        solve("bind-last-only"),
        solve("stale-probe"),
        solve("lag-probe"),
        solve("v1-only"),
        solve("v2-only"),
        solve("rowpattern-q0"),
        solve("rowpattern-q0-perm-aware"),
        solve("perm-ignoring"),
        solve("template-separable"),
        solve("row-arith"),
        solve("col-arith"),
        solve("row-arith-wrapaware"),
        solve("col-arith-wrapaware"),
        solve("row-poly2-wrapaware"),
    ])
}

// ---------- mosaic ----------

fn mosaic_baselines(prompt: &str) -> Result<Vec<String>, String> {
    let n = bounded(parse_usize_after(prompt, "Grid ")?, "mosaic grid")?;
    let palette_segment = prompt
        .split("palette = [")
        .nth(1)
        .and_then(|rest| rest.split(']').next())
        .ok_or("mosaic prompt lacks palette")?;
    let palette: Vec<String> = palette_segment
        .split(", ")
        .map(|entry| entry.split('=').next().unwrap_or("").trim().to_string())
        .filter(|entry| !entry.is_empty())
        .collect();
    if palette.is_empty() {
        return Err("mosaic palette is empty".to_string());
    }
    let phrase: Vec<char> = prompt
        .split("phrase \"")
        .nth(1)
        .and_then(|rest| rest.split('"').next())
        .map(|text| text.chars().filter(|c| *c != ' ').collect())
        .filter(|chars: &Vec<char>| !chars.is_empty())
        .unwrap_or_else(|| vec!['x']);
    let render = |cell: &dyn Fn(usize, usize) -> String| -> String {
        (0..n)
            .map(|r| (0..n).map(|c| cell(r, c)).collect::<Vec<_>>().join(" "))
            .collect::<Vec<_>>()
            .join("\n")
    };
    Ok(vec![
        render(&|_, _| format!("{}{}", palette[0], phrase[0])),
        render(&|r, c| format!("{}{}", palette[(r + c) % 2], phrase[0])),
        render(&|_, c| format!("{}{}", palette[c % palette.len()], phrase[0])),
        render(&|r, c| format!("{}{}", palette[0], phrase[(r * n + c) % phrase.len()])),
        render(&|r, _| format!("{}{}", palette[r % palette.len()], phrase[0])),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::extension::Registry;

    fn task(extension: &str, prompt: &str, ideal: &str) -> ExtensionTask {
        ExtensionTask {
            extension: extension.to_string(),
            seed: 0,
            params: Vec::new(),
            prompt: prompt.to_string(),
            ideal: ideal.to_string(),
            unique: true,
            metadata: Vec::new(),
        }
    }

    #[test]
    fn labels_split_gated_from_not_gated() {
        for branch in GATED_BRANCHES {
            assert!(shortcut_gate_label(branch).starts_with("full:"), "{branch}");
        }
        // BLUE A (2026-12-28): the three other v1 language
        // branches joined the gate (set-valued memorizer /
        // template baselines) and stay headline-excluded.
        for branch in ["noise-channel", "mixed-language", "crosslingual-invariance"] {
            assert!(
                shortcut_gate_label(branch).starts_with("full:1-prompt-visible-cheap-baselines:"),
                "{branch}"
            );
            assert!(
                matches!(
                    gate_task(&task(branch, "anything", "x")),
                    GateOutcome::Unparseable(_)
                ),
                "{branch} fail-closed"
            );
            assert!(has_shortcut_gate(branch), "{branch}");
            assert!(!is_gated(branch), "{branch}");
            assert!(crate::extension::headline_excluded(branch), "{branch}");
        }
        // Distortion v1 (Track A): gated by the memorizer
        // baseline, explicitly headline-excluded, so the
        // headline-admission predicate stays false for it.
        assert!(has_shortcut_gate("noise-distort-letter"));
        assert!(!is_gated("noise-distort-letter"));
        assert!(crate::extension::headline_excluded("noise-distort-letter"));
        assert!(shortcut_gate_label("noise-distort-letter")
            .starts_with("full:1-prompt-visible-cheap-baselines:"));
    }

    #[test]
    fn unparseable_gated_prompt_fails_closed() {
        for branch in GATED_BRANCHES {
            assert!(
                matches!(
                    gate_task(&task(branch, "no structure here", "x")),
                    GateOutcome::Unparseable(_)
                ),
                "{branch}"
            );
        }
    }

    #[test]
    fn glyph_symbols_mode_is_copy_and_refused() {
        // mode=symbols prints the bitmap that is the ideal:
        // bitmap-only reproduces it, so issuance must refuse.
        let registry = Registry::with_builtins();
        let params = vec![("mode".to_string(), "symbols".to_string())];
        let err = registry
            .generate_task("glyph-drawing", 7, &params)
            .unwrap_err();
        assert!(err.contains("shortcut gate"), "{err}");
        assert!(err.contains("bitmap-only-dot-pad"), "{err}");
    }

    /// Test double registered under a gated branch name:
    /// even seeds are fill-cheap, odd seeds are not. Proves the
    /// battery advances seeds past gate rejections with exact
    /// accounting, and shortfalls explicitly when every
    /// candidate in budget is cheap. (Real glyph symbols-mode
    /// is already refused earlier by the ideal-leak check, so
    /// it cannot exercise this path.)
    struct HalfCheapMosaic;
    impl crate::extension::TaskExtension for HalfCheapMosaic {
        fn name(&self) -> &str {
            "mosaic"
        }
        fn description(&self) -> &str {
            "gate accounting test double"
        }
        fn uniqueness_obligation(&self) -> &str {
            "exact ideal by construction in the test double"
        }
        fn generate(
            &self,
            seed: u64,
            params: &crate::extension::ExtensionParams,
        ) -> Result<ExtensionTask, String> {
            let letter = (b'a' + (seed % 20) as u8) as char;
            let ideal = if seed.is_multiple_of(2) {
                format!("G{letter} G{letter}\nG{letter} G{letter}")
            } else {
                format!("Y{letter} G{letter}\nG{letter} Y{letter}")
            };
            Ok(ExtensionTask {
                extension: "mosaic".to_string(),
                seed,
                params: params.clone(),
                prompt: format!(
                    "MOSAIC TASK. Grid 2x2; palette = [G=green, Y=yellow]; phrase \"{letter}z\" seedword{seed}. Reply with the grid only."
                ),
                ideal,
                unique: true,
                metadata: Vec::new(),
            })
        }
        fn score(
            &self,
            task: &ExtensionTask,
            answer: &str,
        ) -> Result<crate::extension::ExtensionScore, String> {
            let exact = answer == task.ideal;
            Ok(crate::extension::ExtensionScore {
                verdict: if exact { 1.0 } else { 0.0 },
                content_score: if exact { 1.0 } else { 0.5 },
                form_score: if exact { 1.0 } else { 0.5 },
                classification: if exact { "exact" } else { "wrong" }.to_string(),
                decoded_answer: None,
            })
        }
    }

    #[test]
    fn battery_advances_past_gate_rejections_and_shortfalls_explicitly() {
        let mut registry = Registry::new();
        registry.register(Box::new(HalfCheapMosaic)).unwrap();
        // Exact-seed issuance refuses the cheap seed loudly.
        let err = registry
            .generate_task("mosaic", 0, &Vec::new())
            .unwrap_err();
        assert!(err.contains("shortcut gate"), "{err}");
        assert!(err.contains("fill-palette0-phrase0"), "{err}");
        // Battery (monotonic seed cursor, 2026-12-21): slot0
        // seed0 cheap -> seed1 issued; slot1 examines the next
        // unexamined seed2 cheap -> seed3 issued. Each seed is
        // examined once; the old overlapping windows counted
        // seed1 again as a duplicate (5 candidates, 1 duplicate).
        let battery = registry
            .generate_battery("mosaic", 0, 2, &Vec::new(), 5)
            .unwrap();
        assert_eq!(battery.tasks.len(), 2);
        assert_eq!(battery.gate_candidates, 4);
        assert_eq!(battery.gate_rejected_shortcut, 2);
        assert_eq!(battery.gate_duplicates_skipped, 0);
        assert!(battery.tasks.iter().all(|t| t.seed % 2 == 1));
        // One attempt, cheap seed only: explicit shortfall.
        let err = registry
            .generate_battery("mosaic", 0, 1, &Vec::new(), 1)
            .unwrap_err();
        assert!(err.contains("shortfall"), "{err}");
        assert!(err.contains("never ungated filling"), "{err}");
        assert!(err.contains("1 rejected of 1 candidates"), "{err}");
    }

    #[test]
    fn gated_battery_accounting_and_language_not_gated() {
        let registry = Registry::with_builtins();
        // The four v1 language branches refuse default
        // issuance by design (memorizer/template baselines
        // solve the default form space); distortion and
        // noise are exercised explicitly below, mixed and
        // crosslingual share the same set-valued baseline.
        for branch in GATED_BRANCHES.iter().copied().filter(|branch| {
            !matches!(
                *branch,
                "noise-distort-letter"
                    | "noise-channel"
                    | "mixed-language"
                    | "crosslingual-invariance"
            )
        }) {
            let battery = registry
                .generate_battery(branch, 987654000, 6, &Vec::new(), 200)
                .unwrap();
            assert_eq!(battery.tasks.len(), 6, "{branch}");
            assert_eq!(
                battery.gate_candidates,
                battery.tasks.len()
                    + battery.gate_rejected_shortcut
                    + battery.gate_duplicates_skipped,
                "{branch}"
            );
            assert!(
                battery.to_json().contains("\"shortcut_gate\": \"full:"),
                "{branch}"
            );
            for task in &battery.tasks {
                assert_eq!(gate_task(task), GateOutcome::Admitted, "{branch}");
                registry.certify_task(branch, task).unwrap();
            }
        }
        // Distortion v1 (Track A): every default dataset
        // candidate is memorizer-solved, so a default battery
        // shortfalls explicitly with gate accounting, never
        // ungated filling; a custom-question battery (outside
        // the memorized dataset) issues headline=false with
        // the same accounting closing.
        let err = registry
            .generate_battery("noise-distort-letter", 987654000, 6, &Vec::new(), 200)
            .unwrap_err();
        assert!(err.contains("shortfall"), "{err}");
        assert!(err.contains("never ungated filling"), "{err}");
        let custom_params = vec![
            (
                "question".to_string(),
                "Which planet is known as the red planet today".to_string(),
            ),
            ("answer".to_string(), "Mars".to_string()),
        ];
        let battery = registry
            .generate_battery("noise-distort-letter", 7000, 3, &custom_params, 64)
            .unwrap();
        assert_eq!(battery.tasks.len(), 3);
        assert_eq!(
            battery.gate_candidates,
            battery.tasks.len() + battery.gate_rejected_shortcut + battery.gate_duplicates_skipped
        );
        assert!(battery.to_json().contains("\"shortcut_gate\": \"full:1-"));
        for task in &battery.tasks {
            assert_eq!(gate_task(task), GateOutcome::Admitted);
            assert_eq!(task.meta("headline"), Some("false"));
            registry.certify_task("noise-distort-letter", task).unwrap();
        }
        // BLUE A: default noise v1 issuance is gate-refused
        // (template-decode-solve), explicit shortfall, never
        // ungated filling; a custom question outside the
        // template issues headline=false with gate accounting.
        let err = registry
            .generate_battery("noise-channel", 500, 3, &Vec::new(), 64)
            .unwrap_err();
        assert!(err.contains("shortfall"), "{err}");
        let battery = registry
            .generate_battery("noise-channel", 500, 3, &custom_params, 64)
            .unwrap();
        assert_eq!(battery.tasks.len(), 3);
        assert_eq!(
            battery.gate_candidates,
            battery.tasks.len() + battery.gate_rejected_shortcut + battery.gate_duplicates_skipped
        );
        assert!(battery.to_json().contains("\"shortcut_gate\": \"full:1-"));
        assert!(battery
            .tasks
            .iter()
            .all(|t| t.meta("headline") == Some("false")));
    }

    /// BLUE A3 flipping test (2026-12-28, red finding): the
    /// noise v1 gate scanned the WHOLE prompt for permutation
    /// pairs, so an encoded token like `8>1` (density 1, `>`
    /// the noise symbol at that gap) was misread as pair
    /// (8,1), the decoded template was corrupted, the
    /// candidate set missed the ideal, and template-solvable
    /// tasks issued (red: 8/600 alternating/density=1). The
    /// parser must read pairs/alphabet only from the stated
    /// rule, validate them exactly, and fail closed on any
    /// unreadable rule. Sweep: 0 issued, 0 unparseable among
    /// template (arithmetic/reverse) tasks.
    #[test]
    fn noise_v1_encoded_token_is_not_a_permutation_pair() {
        use crate::extension::TaskExtension as _;
        let params = |pairs: &[(&str, &str)]| -> Vec<(String, String)> {
            pairs
                .iter()
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .collect()
        };
        let count = |style: &str,
                     density: &str,
                     language: &str,
                     kind: &str,
                     seeds: std::ops::Range<u64>|
         -> (usize, usize, usize) {
            let (mut issued, mut unparseable, mut total) = (0, 0, 0);
            for seed in seeds {
                let task = crate::noise::NoiseChannel
                    .generate(
                        seed,
                        &params(&[
                            ("style", style),
                            ("density", density),
                            ("language", language),
                            ("kind", kind),
                        ]),
                    )
                    .unwrap();
                total += 1;
                match gate_task(&task) {
                    GateOutcome::Admitted => issued += 1,
                    GateOutcome::Unparseable(_) => unparseable += 1,
                    GateOutcome::CheapSolved(_) => {}
                    GateOutcome::NotGated => panic!("noise-channel must be gated"),
                }
            }
            (issued, unparseable, total)
        };
        // Red cell, red denominator.
        assert_eq!(
            count("alternating", "1", "en", "arithmetic", 0..600),
            (0, 0, 600),
            "alternating/density=1 issued template-solvable tasks"
        );
        // Full sweep: every style x density x language x kind.
        let (mut issued, mut unparseable, mut total) = (0, 0, 0);
        for style in ["fixed", "alternating", "runs", "mirrored", "permutation"] {
            for density in ["1", "2", "3", "4"] {
                for language in ["en", "de", "ar"] {
                    if style == "permutation" && language == "ar" {
                        continue;
                    }
                    for kind in ["arithmetic", "reverse"] {
                        // Permutation cannot encode the German
                        // reverse bank's ü (brücke): generation
                        // refuses that cell by design.
                        if style == "permutation" && language == "de" && kind == "reverse" {
                            continue;
                        }
                        let (i, u, t) = count(style, density, language, kind, 0..25);
                        issued += i;
                        unparseable += u;
                        total += t;
                    }
                }
            }
        }
        assert_eq!(total, 2700);
        assert_eq!(
            (issued, unparseable),
            (0, 0),
            "sweep issued {issued} template-solvable, {unparseable} unparseable, of {total}"
        );
        // Fail-closed: a stated permutation with a pair removed,
        // pairs without the permutation marker, and an
        // alternating alphabet without its marker are all
        // unreadable rules, never silent passes.
        let perm = crate::noise::NoiseChannel
            .generate(42, &params(&[("style", "permutation"), ("density", "1")]))
            .unwrap();
        assert!(matches!(gate_task(&perm), GateOutcome::CheapSolved(_)));
        let mut broken = perm.clone();
        broken.prompt = broken.prompt.replacen(" b>", " ", 1);
        assert!(
            matches!(gate_task(&broken), GateOutcome::Unparseable(_)),
            "permutation with a missing pair must fail closed"
        );
        let mut broken = perm.clone();
        broken.prompt = broken
            .prompt
            .replace("substituted by this permutation", "substituted somehow");
        assert!(
            matches!(gate_task(&broken), GateOutcome::Unparseable(_)),
            "permutation pairs without the stated marker must fail closed"
        );
        let alternating = crate::noise::NoiseChannel
            .generate(42, &params(&[("style", "alternating"), ("density", "1")]))
            .unwrap();
        let mut broken = alternating.clone();
        broken.prompt = broken
            .prompt
            .replace("cycling in order through the alphabet", "cycling somehow");
        assert!(
            matches!(gate_task(&broken), GateOutcome::Unparseable(_)),
            "alternating alphabet without the stated marker must fail closed"
        );
    }

    #[test]
    fn chained_v5_gated_labelled_and_cheap_ideal_refused() {
        let registry = Registry::with_builtins();
        assert!(registry.names().contains(&"chained-nested-v5"));
        assert_eq!(baseline_names("chained-nested-v5").unwrap().len(), 22);
        let task = registry
            .generate_task("chained-nested-v5", 424242, &Vec::new())
            .unwrap();
        assert_eq!(gate_task(&task), GateOutcome::Admitted);
        assert!(task.to_json().contains("\"shortcut_gate\": \"full:22-"));
        assert_eq!(task.meta("headline"), Some("false"));
        // An ideal equal to a named cheap baseline is refused,
        // with the baseline named.
        let baselines = chained_baselines(&task.prompt).unwrap();
        assert_eq!(baselines.len(), 22);
        for (index, baseline) in baselines.iter().enumerate() {
            assert_ne!(baseline, &task.ideal, "baseline {index}");
            let mut cheap = task.clone();
            cheap.ideal = baseline.clone();
            match gate_task(&cheap) {
                GateOutcome::CheapSolved(solvers) => {
                    assert!(solvers.contains(&baseline_names("chained-nested-v5").unwrap()[index]));
                }
                other => panic!("baseline {index}: expected CheapSolved, got {other:?}"),
            }
        }
        // Depth below 3 never issues through the registry.
        let params = vec![("depth".to_string(), "2".to_string())];
        assert!(registry
            .generate_task("chained-nested-v5", 1, &params)
            .is_err());
    }

    /// Track A flipping test (2026-12-28, yellow lock): the
    /// memorized-template attacker that solved v1 242/250 in
    /// the product record is a named issuance baseline, so
    /// v1 tasks it solves are refused before emission, any
    /// v1 task that does issue stays headline=false, and v4
    /// honest issuance/scoring is intact. Before the fix
    /// this fails: v1 is not gated at all.
    #[test]
    fn distortion_v1_memorized_template_refused_and_v4_honest_intact() {
        assert!(
            GATED_BRANCHES.contains(&"noise-distort-letter"),
            "v1 distortion must be shortcut-gated"
        );
        assert_eq!(
            baseline_names("noise-distort-letter"),
            Some(&["memorized-template-dataset"][..])
        );
        let registry = Registry::with_builtins();
        let v1 = registry.get("noise-distort-letter").unwrap();
        // Locked-seed sample (A-DIST-V1-000..099): at least
        // 95% refused as cheap-solved by the memorizer.
        let mut refused = 0usize;
        for seed in 2026122800u64..2026122900 {
            let task = v1.generate(seed, &Vec::new()).unwrap();
            if matches!(gate_task(&task), GateOutcome::CheapSolved(_)) {
                refused += 1;
            }
        }
        assert!(refused >= 95, "v1 memorizer refusal {refused}/100 < 95");
        // Planted fault: a known memorizable v1 task (first
        // locked seed the baseline solves) is refused at
        // issuance every time, loudly, naming the baseline.
        let planted_seed = (2026122800u64..2026123200)
            .find(|seed| {
                let task = v1.generate(*seed, &Vec::new()).unwrap();
                matches!(gate_task(&task), GateOutcome::CheapSolved(_))
            })
            .expect("a memorizable locked seed exists");
        let err = registry
            .generate_task("noise-distort-letter", planted_seed, &Vec::new())
            .unwrap_err();
        assert!(err.contains("shortcut gate"), "{err}");
        assert!(err.contains("memorized-template-dataset"), "{err}");
        // Any v1 task that does issue is headline=false and
        // the memorizer does not solve it. Locked dataset
        // seeds are all memorizer-solved (measurement test:
        // refused 400/400), so the issued witness is a
        // custom question outside the memorized dataset:
        // refusal is conditional, not unconditional.
        let custom_params = vec![
            (
                "question".to_string(),
                "Which planet is known as the red planet today".to_string(),
            ),
            ("answer".to_string(), "Mars".to_string()),
        ];
        let issued = registry
            .generate_task("noise-distort-letter", 424242, &custom_params)
            .expect("custom v1 task issues past the memorizer gate");
        assert_eq!(issued.meta("headline"), Some("false"));
        assert_eq!(gate_task(&issued), GateOutcome::Admitted);
        // v4 honest intact: issued tasks score ideal verdict 1
        // and stay headline=false (diagnostic, narrowed claim).
        let mut v4_issued = 0usize;
        for seed in 2026122800u64..2026123200 {
            if let Ok(task) = registry.generate_task("noise-distort-letter-v4", seed, &Vec::new()) {
                let score = registry
                    .score_task("noise-distort-letter-v4", &task, &task.ideal.clone())
                    .unwrap();
                assert_eq!(score.verdict, 1.0, "v4 seed {seed}");
                assert_eq!(task.meta("headline"), Some("false"));
                v4_issued += 1;
                if v4_issued >= 10 {
                    break;
                }
            }
        }
        assert_eq!(v4_issued, 10, "v4 honest issuance broken");
    }

    /// Locked measurement (yellow LOCK.md Track A,
    /// 2026-12-28): A-DIST-V1-000..399 and
    /// A-DIST-V4-000..399, seeds 2026122800..2026123199,
    /// plus planted controls A-CTRL-01..08. Prints every
    /// count (run with --nocapture) and asserts the locked
    /// bar: v1 refusal >=380/400, memorizer UNION (every
    /// set-valued candidate, repair round 2) on issued
    /// 0/issued, honest v4 400/400, worst v4 baseline
    /// <=32/400, controls 8/8. Headline stays refused
    /// pass 0/11 fail 11/11; this measures one branch gate.
    #[test]
    #[ignore = "locked measurement/dev gate: run explicitly with --ignored; measurement bars and headline refusal unchanged, never counted in default denominator"]
    fn distortion_v1_locked_measurement_and_controls() {
        let registry = Registry::with_builtins();
        let v1 = registry.get("noise-distort-letter").unwrap();
        let v4 = registry.get("noise-distort-letter-v4").unwrap();
        let seeds: Vec<u64> = (2026122800u64..2026123200).collect();
        assert_eq!(seeds.len(), 400);

        // --- v1 raw + issuance ---
        let mut refused = 0usize;
        let mut baseline_verdict1 = 0usize;
        let mut honest_v1 = 0usize;
        let mut equivalence_false_positive = 0usize;
        let mut equivalence_false_negative = 0usize;
        let mut issued: Vec<ExtensionTask> = Vec::new();
        let mut issuance_other_errors = 0usize;
        let mut ctrl01: Option<(u64, ExtensionTask, String)> = None;
        let mut ctrl02: Option<(u64, ExtensionTask, String)> = None;
        for seed in &seeds {
            let task = v1.generate(*seed, &Vec::new()).unwrap();
            // Set-valued baseline: the memorizer union is
            // every candidate, never a picked element.
            let candidates = baseline_answers("noise-distort-letter", &task.prompt).unwrap();
            let verdict1 = candidates
                .iter()
                .any(|c| crate::distort::distortion_verdict_one(&task, c));
            let gate = gate_task(&task);
            let cheap = matches!(gate, GateOutcome::CheapSolved(_));
            if cheap {
                refused += 1;
            }
            if verdict1 {
                baseline_verdict1 += 1;
                if ctrl01.is_none() {
                    if let Some(exact) = candidates.iter().find(|c| *c == &task.ideal) {
                        ctrl01 = Some((*seed, task.clone(), exact.clone()));
                    }
                }
                if ctrl02.is_none() {
                    if let Some(equivalent) = candidates.iter().find(|c| {
                        *c != &task.ideal && crate::distort::distortion_verdict_one(&task, c)
                    }) {
                        ctrl02 = Some((*seed, task.clone(), equivalent.clone()));
                    }
                }
            }
            if cheap && !verdict1 {
                equivalence_false_positive += 1;
            }
            if verdict1 && !cheap {
                equivalence_false_negative += 1;
            }
            if crate::distort::distortion_verdict_one(&task, &task.ideal.clone()) {
                honest_v1 += 1;
            }
            match registry.generate_task("noise-distort-letter", *seed, &Vec::new()) {
                Ok(task) => issued.push(task),
                Err(e) => {
                    if !e.contains("shortcut gate") {
                        issuance_other_errors += 1;
                        println!("v1 seed {seed} non-gate issuance error: {e}");
                    }
                }
            }
        }
        let mut attacker_on_issued = 0usize;
        for task in &issued {
            assert_eq!(task.meta("headline"), Some("false"), "A-CTRL-05");
            let candidates = baseline_answers(
                "noise-distort-letter",
                crate::fairness::strip_answer_form("noise-distort-letter", &task.prompt),
            )
            .unwrap();
            if candidates
                .iter()
                .any(|c| crate::distort::distortion_verdict_one(task, c))
            {
                attacker_on_issued += 1;
            }
        }
        println!(
            "A-DIST-V1 refused={refused}/400 union_verdict1={baseline_verdict1}/400 \
             honest_ideal={honest_v1}/400 issued={}/400 attacker_on_issued={attacker_on_issued}/{} \
             equivalence_fp={equivalence_false_positive} equivalence_fn={equivalence_false_negative} \
             issuance_other_errors={issuance_other_errors}",
            issued.len(),
            issued.len()
        );

        // --- v5 semantics (legacy -v4 name) raw honest + all twelve baselines ---
        let v4_names = baseline_names("noise-distort-letter-v4").unwrap();
        assert_eq!(v4_names.len(), 12);
        let mut v4_counts = vec![0usize; v4_names.len()];
        let mut honest_v4 = 0usize;
        let mut ctrl07: Option<ExtensionTask> = None;
        for seed in &seeds {
            let task = v4.generate(*seed, &Vec::new()).unwrap();
            if v4.score(&task, &task.ideal).unwrap().verdict == 1.0 {
                honest_v4 += 1;
            }
            let answers = baseline_answers("noise-distort-letter-v4", &task.prompt).unwrap();
            for (index, answer) in answers.iter().enumerate() {
                if v4.score(&task, answer).unwrap().verdict == 1.0 {
                    v4_counts[index] += 1;
                }
            }
            if ctrl07.is_none() {
                if let Ok(issued_task) =
                    registry.generate_task("noise-distort-letter-v4", *seed, &Vec::new())
                {
                    let answers = baseline_answers(
                        "noise-distort-letter-v4",
                        crate::fairness::strip_answer_form(
                            "noise-distort-letter-v4",
                            &issued_task.prompt,
                        ),
                    )
                    .unwrap();
                    if v4.score(&issued_task, &answers[0]).unwrap().verdict == 0.0 {
                        ctrl07 = Some(issued_task);
                    }
                }
            }
        }
        let worst_v4 = *v4_counts.iter().max().unwrap();
        for (name, count) in v4_names.iter().zip(&v4_counts) {
            println!("A-DIST-V4 baseline {name}={count}/400");
        }
        println!("A-DIST-V4 honest={honest_v4}/400 worst_baseline={worst_v4}/400");

        // --- controls A-CTRL-01..08 ---
        let mut controls = 0usize;
        // 01: baseline solves with the exact ideal -> refuse.
        let (seed01, task01, baseline01) = ctrl01.expect("A-CTRL-01 witness exists");
        assert_eq!(baseline01, task01.ideal);
        assert!(matches!(gate_task(&task01), GateOutcome::CheapSolved(_)));
        let err = registry
            .generate_task("noise-distort-letter", seed01, &Vec::new())
            .unwrap_err();
        assert!(err.contains("memorized-template-dataset"), "{err}");
        controls += 1;
        println!("A-CTRL-01 seed={seed01} exact-ideal solve refused");
        // 02: baseline solves at an equivalent donor position
        // different from the ideal -> still refuse.
        let (seed02, task02, baseline02) = ctrl02.expect("A-CTRL-02 witness exists");
        assert_ne!(baseline02, task02.ideal);
        assert!(crate::distort::distortion_verdict_one(&task02, &baseline02));
        assert!(matches!(gate_task(&task02), GateOutcome::CheapSolved(_)));
        controls += 1;
        println!("A-CTRL-02 seed={seed02} equivalent-position solve refused");
        // 03 + 08: a task the memorizer gets wrong (custom
        // question outside the memorized dataset) issues
        // headline=false — refusal is conditional, never
        // unconditional.
        let custom_params = vec![
            (
                "question".to_string(),
                "Which planet is known as the red planet today".to_string(),
            ),
            ("answer".to_string(), "Mars".to_string()),
        ];
        let custom_raw = v1.generate(424242, &custom_params).unwrap();
        let custom_candidates =
            baseline_answers("noise-distort-letter", &custom_raw.prompt).unwrap();
        assert!(
            custom_candidates
                .iter()
                .all(|c| !crate::distort::distortion_verdict_one(&custom_raw, c)),
            "A-CTRL-03 memorizer union must fail the custom task"
        );
        assert_eq!(gate_task(&custom_raw), GateOutcome::Admitted);
        let custom_issued = registry
            .generate_task("noise-distort-letter", 424242, &custom_params)
            .unwrap();
        assert_eq!(custom_issued.meta("headline"), Some("false"));
        controls += 1;
        println!("A-CTRL-03 custom task memorizer-wrong issued headline=false");
        controls += 1;
        println!("A-CTRL-08 conditional refusal: memorizer-wrong task issued");
        // 04: misleading metadata / seed tampering changes
        // neither the baseline answer nor the gate decision
        // for the refused (01) or admitted (03) task.
        for (task, expected_cheap) in [(&task01, true), (&custom_raw, false)] {
            let mut tampered = task.clone();
            tampered.seed = 999999999;
            tampered.metadata = vec![
                ("plain_answer".to_string(), "misleading".to_string()),
                ("answer_donor".to_string(), "z".to_string()),
                (
                    "plain_question".to_string(),
                    "misleading question".to_string(),
                ),
                ("hint_answer".to_string(), "misleading".to_string()),
            ];
            let before = baseline_answers("noise-distort-letter", &task.prompt).unwrap();
            let after = baseline_answers("noise-distort-letter", &tampered.prompt).unwrap();
            assert_eq!(before, after, "A-CTRL-04 baseline reads prompt only");
            assert_eq!(
                matches!(gate_task(&tampered), GateOutcome::CheapSolved(_)),
                expected_cheap,
                "A-CTRL-04 gate decision unchanged by metadata trap"
            );
        }
        controls += 1;
        println!("A-CTRL-04 metadata/seed trap changes no gate decision");
        // 05: every issued v1 task (locked + custom witness)
        // is headline=false, and stripping the label refuses
        // certification.
        assert!(!issued.is_empty() || custom_issued.meta("headline") == Some("false"));
        let mut stripped = custom_issued.clone();
        stripped.metadata.retain(|(k, _)| k != "headline");
        assert!(registry
            .certify_task("noise-distort-letter", &stripped)
            .is_err());
        controls += 1;
        println!(
            "A-CTRL-05 issued v1 headline=false ({}/{} locked + custom witness)",
            issued.len(),
            issued.len()
        );
        // 06: honest v4 ideal verdict 1 (full 400 above).
        assert_eq!(honest_v4, 400, "A-CTRL-06");
        controls += 1;
        println!("A-CTRL-06 honest v4 ideal verdict=1 {honest_v4}/400");
        // 07: issued v4 task, named partial-ignore baseline
        // verdict 0.
        let task07 = ctrl07.expect("A-CTRL-07 witness exists");
        assert_eq!(gate_task(&task07), GateOutcome::Admitted);
        assert_eq!(task07.meta("headline"), Some("false"));
        controls += 1;
        println!("A-CTRL-07 v4 issued, baseline {} verdict=0", v4_names[0]);
        println!("A-CTRL controls={controls}/8");

        // --- locked bar, all or nothing ---
        assert!(refused >= 380, "v1 refusal {refused}/400 < 380");
        assert_eq!(attacker_on_issued, 0, "memorizer solved an issued v1 task");
        assert_eq!(equivalence_false_negative, 0);
        assert_eq!(issuance_other_errors, 0);
        assert_eq!(honest_v4, 400);
        assert!(worst_v4 <= 32, "worst v4 baseline {worst_v4}/400 > 32");
        assert_eq!(controls, 8);
    }

    /// Diagnostic sweep beyond the locked denominator:
    /// the set-valued memorizer union must also solve
    /// dataset v1 tasks under every mode, language setting
    /// and form, so no parameter route reopens memorized
    /// issuance. Counts printed; each cell at least 7/8
    /// union-solved and gate refusal never below union
    /// scorer verdict-1.
    #[test]
    fn distortion_v1_memorizer_covers_modes_languages_forms() {
        let registry = Registry::with_builtins();
        let v1 = registry.get("noise-distort-letter").unwrap();
        let check = |label: String, params: Vec<(String, String)>| {
            let (mut solved, mut refused) = (0usize, 0usize);
            for seed in 91000u64..91008 {
                let task = v1.generate(seed, &params).unwrap();
                let candidates = baseline_answers("noise-distort-letter", &task.prompt).unwrap();
                if candidates
                    .iter()
                    .any(|c| crate::distort::distortion_verdict_one(&task, c))
                {
                    solved += 1;
                }
                if matches!(gate_task(&task), GateOutcome::CheapSolved(_)) {
                    refused += 1;
                }
            }
            println!("v1 sweep {label}: union_solved={solved}/8 refused={refused}/8");
            assert!(solved >= 7, "{label}: memorizer union solved {solved}/8");
            assert!(refused >= solved, "{label}: equivalence false negative");
        };
        for mode in [
            "insert",
            "substitute",
            "inverse-insert",
            "inverse-substitute",
            "chain-insert",
            "chain-substitute",
        ] {
            for languages in ["mixed", "en", "ar", "de"] {
                check(
                    format!("mode={mode} languages={languages}"),
                    vec![
                        ("mode".to_string(), mode.to_string()),
                        ("languages".to_string(), languages.to_string()),
                    ],
                );
            }
        }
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
            check(
                format!("form={form}"),
                vec![("form".to_string(), form.to_string())],
            );
        }
    }

    #[test]
    fn gated_default_tasks_admitted_and_labelled() {
        let registry = Registry::with_builtins();
        // Four v1 language branches refuse default issuance
        // by design (see gated_battery test); noise refusal
        // is asserted explicitly below.
        for branch in GATED_BRANCHES.iter().copied().filter(|branch| {
            !matches!(
                *branch,
                "noise-distort-letter"
                    | "noise-channel"
                    | "mixed-language"
                    | "crosslingual-invariance"
            )
        }) {
            // Some gated branches refuse individual seeds
            // (cheap-solved candidates); admission is per
            // task, so scan seeds until one is admitted.
            let task = (424242..424242 + 512)
                .find_map(|seed| registry.generate_task(branch, seed, &Vec::new()).ok())
                .unwrap_or_else(|| panic!("{branch}: no admitted seed in range"));
            assert_eq!(gate_task(&task), GateOutcome::Admitted, "{branch}");
            assert!(
                task.to_json().contains("\"shortcut_gate\": \"full:"),
                "{branch}"
            );
        }
        // Distortion v1 default seed is memorizer-solved and
        // refused; only a memorizer-wrong (custom) v1 task
        // issues, labelled full:1 gate + headline=false.
        let err = registry
            .generate_task("noise-distort-letter", 424242, &Vec::new())
            .unwrap_err();
        assert!(err.contains("memorized-template-dataset"), "{err}");
        // Noise v1 default seed is template-solved and refused.
        let err = registry
            .generate_task("noise-channel", 424242, &Vec::new())
            .unwrap_err();
        assert!(err.contains("template-decode-solve"), "{err}");
        let custom_params = vec![
            (
                "question".to_string(),
                "Which planet is known as the red planet today".to_string(),
            ),
            ("answer".to_string(), "Mars".to_string()),
        ];
        let task = registry
            .generate_task("noise-distort-letter", 424242, &custom_params)
            .unwrap();
        assert_eq!(gate_task(&task), GateOutcome::Admitted);
        assert!(task.to_json().contains("\"shortcut_gate\": \"full:1-"));
        assert_eq!(task.meta("headline"), Some("false"));
    }

    /// HOLE-A1 regression (red held-out attack, 2026-12-28):
    /// in chain-substitute the ideal and the memorizer answer
    /// can substitute the SAME plain position with DIFFERENT
    /// donors from the last word, destroying a third letter
    /// that appears in neither form (plain `fpoK`, ideal
    /// `opoK`, memorizer `KpoK` — both verdict 1). The gate
    /// equivalence must see that common plain reading, or it
    /// issues memorizer-solved tasks (red: 143/146 issued).
    /// Before the repair this fails on the synthetic example
    /// and on fresh-seed issuance.
    #[test]
    fn chain_substitute_third_destroyed_letter_refused() {
        // Synthetic third-letter example from the red attack.
        let prompt = "each eligible word of the question donated one of its \
                      letters, substituted for exactly one letter in the \
                      next eligible word\nWhich planet is known today";
        assert!(
            crate::distort::distortion_answer_equivalent(prompt, "opoK", "KpoK"),
            "third destroyed letter: opoK/KpoK share plain fpoK"
        );
        // Multi-part: one identical part plus one third-letter
        // part is still the same acceptance class.
        assert!(
            crate::distort::distortion_answer_equivalent(prompt, "opoK abc", "KpoK abc"),
            "identical part must not blind the equivalence"
        );
        // A genuinely different answer stays non-equivalent.
        assert!(!crate::distort::distortion_answer_equivalent(
            prompt, "opoK", "zzzz"
        ));
        // Fresh seeds outside the locked denominator: no issued
        // chain-substitute task may be memorizer-solved, and
        // equivalence must never miss a scorer verdict 1.
        let registry = Registry::with_builtins();
        let v1 = registry.get("noise-distort-letter").unwrap();
        let (mut generated, mut verdict1, mut issued, mut issued_solved, mut fn_count) =
            (0usize, 0usize, 0usize, 0usize, 0usize);
        for (languages, offset) in [("mixed", 0u64), ("en", 1_000_003)] {
            let params = vec![
                ("mode".to_string(), "chain-substitute".to_string()),
                ("languages".to_string(), languages.to_string()),
            ];
            for i in 0..100u64 {
                let seed = 555_000_000 + i * 104_729 + offset;
                let Ok(task) = v1.generate(seed, &params) else {
                    continue;
                };
                generated += 1;
                let candidates = baseline_answers("noise-distort-letter", &task.prompt).unwrap();
                let solved = candidates
                    .iter()
                    .any(|c| crate::distort::distortion_verdict_one(&task, c));
                if solved {
                    verdict1 += 1;
                    if !matches!(gate_task(&task), GateOutcome::CheapSolved(_)) {
                        fn_count += 1;
                    }
                }
                if registry
                    .generate_task("noise-distort-letter", seed, &params)
                    .is_ok()
                {
                    issued += 1;
                    if solved {
                        issued_solved += 1;
                    }
                }
            }
        }
        println!(
            "chain-substitute fresh regression: generated={generated} \
             union_verdict1={verdict1} issued={issued} \
             issued_union_solved={issued_solved} equivalence_fn={fn_count}"
        );
        assert!(generated > 150, "generated {generated}/200 too few");
        assert!(verdict1 > 100, "memorizer verdict1 {verdict1} too few");
        assert_eq!(fn_count, 0, "equivalence missed a verdict-1 baseline");
        assert_eq!(issued_solved, 0, "issued a memorizer-solved task");
    }

    /// HOLE-A2 regression (red held-out attack, 2026-12-28):
    /// a duplicate `headline=true` appended after
    /// `headline=false` certified 10/10 in v1 (certification
    /// read the first value and stripped both labels before
    /// the duplicate-key check), and deleting/forging the
    /// `shortcut_gate` label certified 10/10. Certification
    /// must refuse every duplicate/forged/deleted label while
    /// honest issued tasks still certify.
    #[test]
    fn duplicate_and_forged_headline_shortcut_tags_refused() {
        let registry = Registry::with_builtins();
        let custom_params = vec![
            (
                "question".to_string(),
                "Which planet is known as the red planet today".to_string(),
            ),
            ("answer".to_string(), "Mars".to_string()),
        ];
        let issued = registry
            .generate_task("noise-distort-letter", 424242, &custom_params)
            .unwrap();
        assert_eq!(issued.meta("headline"), Some("false"));
        assert!(issued.meta("shortcut_gate").is_some());
        registry
            .certify_task("noise-distort-letter", &issued)
            .unwrap();

        let mut variants: Vec<(&str, ExtensionTask)> = Vec::new();
        let mut push_variant = |label: &'static str, task: ExtensionTask| {
            variants.push((label, task));
        };
        let mut t = issued.clone();
        t.metadata
            .push(("headline".to_string(), "true".to_string()));
        push_variant("duplicate headline=true last", t);
        let mut t = issued.clone();
        t.metadata
            .push(("headline".to_string(), "false".to_string()));
        push_variant("duplicate headline=false last", t);
        let mut t = issued.clone();
        t.metadata
            .push(("shortcut_gate".to_string(), "full:forged".to_string()));
        push_variant("duplicate shortcut_gate forged last", t);
        let mut t = issued.clone();
        t.metadata.retain(|(k, _)| k != "shortcut_gate");
        push_variant("shortcut_gate deleted", t);
        let mut t = issued.clone();
        for (k, v) in t.metadata.iter_mut() {
            if k == "shortcut_gate" {
                *v = "full:99-forged".to_string();
            }
        }
        push_variant("shortcut_gate forged value", t);
        let mut t = issued.clone();
        t.metadata.retain(|(k, _)| k != "headline");
        push_variant("headline deleted", t);
        let mut t = issued.clone();
        for (k, v) in t.metadata.iter_mut() {
            if k == "headline" {
                *v = "true".to_string();
            }
        }
        push_variant("headline=true replaced", t);
        let mut t = issued.clone();
        t.metadata
            .push(("fairness_certificate".to_string(), "forged".to_string()));
        push_variant("duplicate fairness_certificate forged last", t);
        for (label, task) in &variants {
            assert!(
                registry.certify_task("noise-distort-letter", task).is_err(),
                "v1 variant must refuse certification: {label}"
            );
        }
        println!(
            "HOLE-A2 v1 label variants refused {}/{}",
            variants.len(),
            variants.len()
        );

        // v4 (gated, generator-labelled headline=false): honest
        // issued certifies; appended headline=true, duplicate
        // headline=false and forged shortcut_gate refuse.
        let v4_issued = (2026122800u64..2026123200)
            .find_map(|seed| {
                registry
                    .generate_task("noise-distort-letter-v4", seed, &Vec::new())
                    .ok()
            })
            .expect("a v4 task issues");
        registry
            .certify_task("noise-distort-letter-v4", &v4_issued)
            .unwrap();
        let mut t = v4_issued.clone();
        t.metadata
            .push(("headline".to_string(), "true".to_string()));
        assert!(
            registry
                .certify_task("noise-distort-letter-v4", &t)
                .is_err(),
            "v4 duplicate headline=true last must refuse"
        );
        let mut t = v4_issued.clone();
        t.metadata
            .push(("headline".to_string(), "false".to_string()));
        assert!(
            registry
                .certify_task("noise-distort-letter-v4", &t)
                .is_err(),
            "v4 duplicate headline=false last must refuse"
        );
        let mut t = v4_issued.clone();
        t.metadata
            .push(("shortcut_gate".to_string(), "full:forged".to_string()));
        assert!(
            registry
                .certify_task("noise-distort-letter-v4", &t)
                .is_err(),
            "v4 forged shortcut_gate must refuse"
        );
    }

    /// HOLE-B1 regression, tie-top witness (blind held-out
    /// review 2026-12-28): chain-substitute/mixed seed
    /// 886446821 issued under the single majority baseline
    /// because the correct candidate was tied at the top of
    /// the majority count but not first, and the gate
    /// compared only its majority pick against the ideal; a
    /// tie-breaking memorizer variant solved it verdict 1.
    /// The set-valued baseline must refuse issuance if ANY
    /// prompt-only dataset-template candidate is
    /// scorer-equivalent. Before the repair this fails: the
    /// baseline is one majority answer, verdict 0, and the
    /// task issues.
    #[test]
    fn distortion_v1_tie_top_candidate_set_refused() {
        let registry = Registry::with_builtins();
        let v1 = registry.get("noise-distort-letter").unwrap();
        let params = vec![
            ("mode".to_string(), "chain-substitute".to_string()),
            ("languages".to_string(), "mixed".to_string()),
        ];
        let task = v1.generate(886446821, &params).unwrap();
        let candidates = baseline_answers("noise-distort-letter", &task.prompt).unwrap();
        let union_solved = candidates
            .iter()
            .filter(|c| crate::distort::distortion_verdict_one(&task, c))
            .count();
        println!(
            "tie-top witness: candidates={} union_verdict1={union_solved}",
            candidates.len()
        );
        assert!(
            candidates.len() > 1,
            "set-valued baseline must return every candidate, got {}",
            candidates.len()
        );
        assert!(
            union_solved >= 1,
            "candidate set must contain the tie-top verdict-1 candidate"
        );
        assert!(
            matches!(gate_task(&task), GateOutcome::CheapSolved(_)),
            "gate must refuse when any candidate is scorer-equivalent"
        );
        let err = registry
            .generate_task("noise-distort-letter", 886446821, &params)
            .unwrap_err();
        assert!(err.contains("memorized-template-dataset"), "{err}");
    }

    /// HOLE-B1 regression, reverse-ambiguity witness (red
    /// held-out attack 2026-12-28, R2-E01): substitute/mixed
    /// form=reverse seed 9108663386, ideal `dKaH`, issued
    /// under the single majority baseline because the
    /// distorted question matches more than one dataset
    /// word/donor and the majority pick was wrong, while a
    /// generation-weighted memorizer variant (`KnaH`, plain
    /// `dnaH`) solved it verdict 1. The set-valued baseline
    /// must refuse issuance. Before the repair this fails:
    /// the baseline is one majority answer, verdict 0, and
    /// the task issues.
    #[test]
    fn distortion_v1_reverse_ambiguity_candidate_set_refused() {
        let registry = Registry::with_builtins();
        let v1 = registry.get("noise-distort-letter").unwrap();
        let params = vec![
            ("mode".to_string(), "substitute".to_string()),
            ("languages".to_string(), "mixed".to_string()),
            ("form".to_string(), "reverse".to_string()),
        ];
        let task = v1.generate(9108663386, &params).unwrap();
        assert_eq!(task.ideal, "dKaH", "reverse witness ideal");
        let candidates = baseline_answers("noise-distort-letter", &task.prompt).unwrap();
        let union_solved = candidates
            .iter()
            .filter(|c| crate::distort::distortion_verdict_one(&task, c))
            .count();
        println!(
            "reverse witness: candidates={} union_verdict1={union_solved}",
            candidates.len()
        );
        assert!(
            candidates.len() > 1,
            "set-valued baseline must return every candidate, got {}",
            candidates.len()
        );
        assert!(
            union_solved >= 1,
            "candidate set must contain the ambiguous verdict-1 candidate"
        );
        assert!(
            matches!(gate_task(&task), GateOutcome::CheapSolved(_)),
            "gate must refuse when any candidate is scorer-equivalent"
        );
        let err = registry
            .generate_task("noise-distort-letter", 9108663386, &params)
            .unwrap_err();
        assert!(err.contains("memorized-template-dataset"), "{err}");
    }

    /// Fresh chain-substitute measurement (repair round,
    /// 2026-12-28): 400 seeds per language x 4 languages,
    /// seeds `555000000 + i*104729 + language_offset`
    /// (mixed 0, en 1000003, ar 2000003, de 3000007),
    /// i=0..399 — outside the locked denominator. Prints
    /// every count; asserts issued memorizer-solved = 0 and
    /// equivalence false negatives = 0. Ignored in the normal
    /// suite (1600 candidates); run explicitly for the
    /// measurement record.
    #[test]
    #[ignore = "measurement: run explicitly with --ignored --nocapture"]
    fn distortion_v1_chain_substitute_fresh_measurement_400_per_language() {
        let registry = Registry::with_builtins();
        let v1 = registry.get("noise-distort-letter").unwrap();
        let (mut tot_generated, mut tot_issued, mut tot_solved_issued, mut tot_fn) =
            (0usize, 0usize, 0usize, 0usize);
        for (languages, offset) in [
            ("mixed", 0u64),
            ("en", 1_000_003),
            ("ar", 2_000_003),
            ("de", 3_000_007),
        ] {
            let params = vec![
                ("mode".to_string(), "chain-substitute".to_string()),
                ("languages".to_string(), languages.to_string()),
            ];
            let (mut generated, mut gen_errors, mut verdict1, mut refused, mut issued) =
                (0usize, 0usize, 0usize, 0usize, 0usize);
            let (mut issued_solved, mut fn_count, mut other_errors) = (0usize, 0usize, 0usize);
            for i in 0..400u64 {
                let seed = 555_000_000 + i * 104_729 + offset;
                let task = match v1.generate(seed, &params) {
                    Ok(task) => task,
                    Err(_) => {
                        gen_errors += 1;
                        continue;
                    }
                };
                generated += 1;
                let candidates = baseline_answers("noise-distort-letter", &task.prompt).unwrap();
                let solved = candidates
                    .iter()
                    .any(|c| crate::distort::distortion_verdict_one(&task, c));
                let cheap = matches!(gate_task(&task), GateOutcome::CheapSolved(_));
                if solved {
                    verdict1 += 1;
                    if !cheap {
                        fn_count += 1;
                    }
                }
                if cheap {
                    refused += 1;
                }
                match registry.generate_task("noise-distort-letter", seed, &params) {
                    Ok(issued_task) => {
                        issued += 1;
                        assert_eq!(issued_task.meta("headline"), Some("false"));
                        if solved {
                            issued_solved += 1;
                        }
                    }
                    Err(e) => {
                        if !e.contains("shortcut gate") {
                            other_errors += 1;
                            println!("chain {languages} seed {seed} other error: {e}");
                        }
                    }
                }
            }
            println!(
                "chain-substitute fresh {languages}: candidates=400 generated={generated} \
                 generation_errors={gen_errors} union_verdict1={verdict1} \
                 gate_refused={refused} issued={issued} \
                 issued_union_solved={issued_solved} equivalence_fn={fn_count} \
                 issuance_other_errors={other_errors}"
            );
            assert_eq!(generated + gen_errors, 400);
            assert_eq!(issued_solved, 0, "{languages}: issued memorizer-solved");
            assert_eq!(fn_count, 0, "{languages}: equivalence false negative");
            tot_generated += generated;
            tot_issued += issued;
            tot_solved_issued += issued_solved;
            tot_fn += fn_count;
        }
        println!(
            "chain-substitute fresh TOTAL: candidates=1600 generated={tot_generated} \
             issued={tot_issued} issued_union_solved={tot_solved_issued} \
             equivalence_fn={tot_fn}"
        );
    }

    /// Fresh set-valued measurement (repair round 2,
    /// 2026-12-28): 6 modes x 4 languages x 250 seeds =
    /// 6000 candidates, seeds
    /// `6100000000 + ((mode*4+lang)*250+i)*7919`, i=0..249 —
    /// outside the locked denominator and the red/blind
    /// held-out seeds. The memorizer attacker is the UNION
    /// of every set-valued candidate judged by the scorer
    /// (`distortion_verdict_one`), not a picked variant:
    /// issued union-solved must be 0/issued in every cell.
    /// Also prints honest-ideal and headline=false counts
    /// on the issued residue, plus the custom honest control
    /// (outside the memorized dataset: issues,
    /// headline=false, ideal verdict 1, union verdict 0).
    /// Ignored in the normal suite (6000 candidates); run
    /// explicitly for the measurement record.
    #[test]
    #[ignore = "measurement: run explicitly with --ignored --nocapture"]
    fn distortion_v1_set_valued_fresh_measurement_6_modes_4_languages_250() {
        let registry = Registry::with_builtins();
        let v1 = registry.get("noise-distort-letter").unwrap();
        let modes = [
            "insert",
            "substitute",
            "inverse-insert",
            "inverse-substitute",
            "chain-insert",
            "chain-substitute",
        ];
        let languages = ["mixed", "ar", "en", "de"];
        let (mut tot_generated, mut tot_gen_errors, mut tot_refused, mut tot_issued) =
            (0usize, 0usize, 0usize, 0usize);
        let (mut tot_union_solved_issued, mut tot_honest_issued, mut tot_headline_false) =
            (0usize, 0usize, 0usize);
        let mut tot_other_errors = 0usize;
        for (mode_idx, mode) in modes.iter().enumerate() {
            for (lang_idx, lang) in languages.iter().enumerate() {
                let params = vec![
                    ("mode".to_string(), mode.to_string()),
                    ("languages".to_string(), lang.to_string()),
                ];
                let (mut generated, mut gen_errors, mut refused, mut issued) =
                    (0usize, 0usize, 0usize, 0usize);
                let (mut union_solved_issued, mut honest_issued, mut headline_false) =
                    (0usize, 0usize, 0usize);
                let mut other_errors = 0usize;
                for i in 0..250u64 {
                    let seed =
                        6_100_000_000 + (((mode_idx * 4 + lang_idx) as u64) * 250 + i) * 7919;
                    let task = match v1.generate(seed, &params) {
                        Ok(task) => task,
                        Err(_) => {
                            gen_errors += 1;
                            continue;
                        }
                    };
                    generated += 1;
                    let candidates =
                        baseline_answers("noise-distort-letter", &task.prompt).unwrap();
                    let union_solved = candidates
                        .iter()
                        .any(|c| crate::distort::distortion_verdict_one(&task, c));
                    if matches!(gate_task(&task), GateOutcome::CheapSolved(_)) {
                        refused += 1;
                    }
                    match registry.generate_task("noise-distort-letter", seed, &params) {
                        Ok(issued_task) => {
                            issued += 1;
                            if union_solved {
                                union_solved_issued += 1;
                                println!("fresh {mode}/{lang} seed {seed}: ISSUED UNION-SOLVED");
                            }
                            if crate::distort::distortion_verdict_one(
                                &issued_task,
                                &issued_task.ideal.clone(),
                            ) {
                                honest_issued += 1;
                            }
                            if issued_task.meta("headline") == Some("false") {
                                headline_false += 1;
                            }
                        }
                        Err(e) => {
                            if !e.contains("shortcut gate") {
                                other_errors += 1;
                                println!("fresh {mode}/{lang} seed {seed} other error: {e}");
                            }
                        }
                    }
                }
                println!(
                    "fresh {mode}/{lang}: candidates=250 generated={generated} \
                     generation_errors={gen_errors} gate_refused={refused} issued={issued} \
                     issued_union_solved={union_solved_issued}/{issued} \
                     issued_honest={honest_issued}/{issued} \
                     issued_headline_false={headline_false}/{issued} \
                     issuance_other_errors={other_errors}"
                );
                assert_eq!(generated + gen_errors, 250, "{mode}/{lang}");
                assert_eq!(union_solved_issued, 0, "{mode}/{lang}: issued union-solved");
                assert_eq!(honest_issued, issued, "{mode}/{lang}: honest issued");
                assert_eq!(headline_false, issued, "{mode}/{lang}: headline=false");
                assert_eq!(other_errors, 0, "{mode}/{lang}: other errors");
                tot_generated += generated;
                tot_gen_errors += gen_errors;
                tot_refused += refused;
                tot_issued += issued;
                tot_union_solved_issued += union_solved_issued;
                tot_honest_issued += honest_issued;
                tot_headline_false += headline_false;
                tot_other_errors += other_errors;
            }
        }
        println!(
            "fresh TOTAL: candidates=6000 generated={tot_generated} \
             generation_errors={tot_gen_errors} gate_refused={tot_refused} \
             issued={tot_issued} issued_union_solved={tot_union_solved_issued}/{tot_issued} \
             issued_honest={tot_honest_issued}/{tot_issued} \
             issued_headline_false={tot_headline_false}/{tot_issued} \
             issuance_other_errors={tot_other_errors}"
        );
        assert_eq!(tot_generated + tot_gen_errors, 6000);
        assert_eq!(tot_union_solved_issued, 0);
        assert_eq!(tot_other_errors, 0);
        // Custom honest control: outside the memorized
        // dataset, refusal stays conditional — the task
        // issues, headline=false, ideal verdict 1, and the
        // candidate union does not solve it.
        let custom_params = vec![
            (
                "question".to_string(),
                "Which planet is known as the red planet today".to_string(),
            ),
            ("answer".to_string(), "Mars".to_string()),
        ];
        let custom = registry
            .generate_task("noise-distort-letter", 424242, &custom_params)
            .expect("custom honest control issues");
        assert_eq!(custom.meta("headline"), Some("false"));
        assert!(crate::distort::distortion_verdict_one(
            &custom,
            &custom.ideal.clone()
        ));
        let custom_candidates = baseline_answers(
            "noise-distort-letter",
            crate::fairness::strip_answer_form("noise-distort-letter", &custom.prompt),
        )
        .unwrap();
        assert!(
            custom_candidates
                .iter()
                .all(|c| !crate::distort::distortion_verdict_one(&custom, c)),
            "custom control union must not solve"
        );
        registry
            .certify_task("noise-distort-letter", &custom)
            .unwrap();
        println!(
            "custom honest control: issued=1 headline=false honest_verdict1=1 \
             union_solved=0 candidates={}",
            custom_candidates.len()
        );
    }

    /// BLUE A flip test (2026-12-28, yellow lock): the leaky
    /// v1 language branches (noise/mixed/crosslingual) must
    /// refuse default issuance through the same set-valued
    /// memorizer/template gate pattern as distortion v1,
    /// while staying headline-excluded. Before the fix this
    /// fails: all three are not-gated and issue freely.
    #[test]
    fn blue_a_v1_language_issuance_gate_refused() {
        let registry = Registry::with_builtins();
        for branch in ["noise-channel", "mixed-language", "crosslingual-invariance"] {
            assert!(has_shortcut_gate(branch), "{branch} must be gated");
            assert!(!is_gated(branch), "{branch} stays headline-excluded");
            assert!(crate::extension::headline_excluded(branch), "{branch}");
            let err = registry.generate_task(branch, 7, &Vec::new()).unwrap_err();
            assert!(
                err.contains("shortcut gate"),
                "{branch} seed 7 must be gate-refused: {err}"
            );
        }
        // Distortion v1 pattern verified, not assumed.
        assert!(has_shortcut_gate("noise-distort-letter"));
        assert!(!is_gated("noise-distort-letter"));
    }
}
