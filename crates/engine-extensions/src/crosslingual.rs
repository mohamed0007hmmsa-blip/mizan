//! Cross-lingual invariance pairs (2026-12-18): the *same*
//! underlying question, with the *same* proven ideal answer,
//! rendered as an Arabic variant, an English variant and a
//! German variant. A model that understands the question should
//! score the same verdict in every language; the paired delta
//! between variants therefore measures language-dependence of
//! the answer, separated from question difficulty, because
//! difficulty is held fixed inside the pair by construction.
//!
//! Construction. Built-in variants come from the trilingual
//! dataset ([`crate::dataset`]): each entry's word slots carry
//! an Arabic, English and German form, so one entry renders
//! three monolingual questions (plus a monolingual instruction
//! line) over one known answer. The three variants share one
//! `pair_id` in engine-private metadata (never in the prompt:
//! the tested model must not see the pairing) and one ideal
//! string, byte for byte. A user-supplied triple is also
//! accepted (`question_ar` + `question_en` + `question_de` +
//! `answer`); the user asserts the three renderings ask the
//! same question, the engine holds the answer fixed.
//!
//! One dataset form is excluded: `parity`, whose known answer
//! is the English word `even`/`odd`. A language-bound answer
//! word cannot be the shared ideal of an Arabic and a German
//! variant without leaking a canonical answer language into
//! the prompt, so parity entries never enter this pool
//! (asking for `form=parity` is a loud error, not a silent
//! substitution). Every remaining form's answer is a number, a
//! fixed target-language word, or a letter of a fixed literal
//! word — identical across renderings by construction.
//!
//! Seed semantics. Default (`language=rotate`): seed `3p + v`
//! is variant `v` (0 = Arabic, 1 = English, 2 = German) of
//! pair seed `p`, so consecutive seeds walk variant triples of
//! successive entries and [`Crosslingual::generate_variants`]
//! returns exactly the tasks `generate(3p)`, `generate(3p+1)`,
//! `generate(3p+2)`. With a fixed `language=ar|en|de`, the seed
//! indexes the entry directly, so consecutive seeds give
//! distinct entries in that one language (strict-distinct
//! batteries in a single language stay efficient). The
//! `seed_mode` metadata records which semantics produced a
//! task; `pair_id` is a hash of the three rendered questions
//! plus the ideal, so it identifies the underlying question
//! under either semantics.
//!
//! Scoring is exact: verdict 1.0 iff the answer is exactly the
//! shared ideal, else 0.0, with content similarity and
//! exact-answer form compliance reported alongside, never
//! instead. Paired analysis helpers ([`invariance_delta`],
//! [`invariance_spread`]) report verdict differences inside a
//! pair; the abstract properties (delta zero iff verdicts
//! equal, spread zero iff all verdicts equal) are proven in
//! `lean/MeasurementAnalysis.lean`.

use crate::dataset::{builtin_dataset, LANGUAGES};
use crate::extension::{
    param, reject_unknown_params, ExtensionParams, ExtensionScore, ExtensionTask, TaskExtension,
};
use crate::noise::similarity;

/// Monolingual instruction line per variant, in
/// [`LANGUAGES`] order (Arabic, English, German). The
/// instruction is part of the rendering: a variant must not
/// smuggle in a second language that could carry the answer.
const INSTRUCTIONS: [&str; 3] = [
    "أجب عن السؤال التالي. اكتب الإجابة الدقيقة فقط، دون أي شرح.",
    "Answer the following question. Write only the exact answer, with no explanation.",
    "Beantworte die folgende Frage. Schreibe nur die genaue Antwort, ohne Erklärung.",
];

/// Dataset form excluded from the cross-lingual pool because
/// its answer word is bound to one language (see module docs).
const EXCLUDED_FORM: &str = "parity";

/// Which variant a single `generate` call emits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LanguageMode {
    /// Variant rotates with the seed: seed `3p + v`, variant `v`.
    Rotate,
    /// One fixed variant index; the seed indexes the entry.
    Fixed(usize),
}

/// Parsed, validated cross-lingual options.
#[derive(Clone, Debug)]
struct CrosslingualOptions {
    mode: LanguageMode,
    form: Option<String>,
    /// User-supplied triple: ([ar, en, de] questions, answer).
    custom: Option<([String; 3], String)>,
}

impl CrosslingualOptions {
    fn parse(params: &ExtensionParams) -> Result<CrosslingualOptions, String> {
        reject_unknown_params(
            params,
            &[
                "language",
                "form",
                "question_ar",
                "question_en",
                "question_de",
                "answer",
            ],
            "crosslingual-invariance",
        )?;
        let mode = match param(params, "language").unwrap_or("rotate") {
            "rotate" => LanguageMode::Rotate,
            code => match LANGUAGES.iter().position(|l| l == &code) {
                Some(index) => LanguageMode::Fixed(index),
                None => {
                    return Err(format!(
                        "unknown language {code:?} (expected rotate|{})",
                        LANGUAGES.join("|")
                    ))
                }
            },
        };
        let questions = [
            param(params, "question_ar"),
            param(params, "question_en"),
            param(params, "question_de"),
        ];
        let answer = param(params, "answer");
        let custom = if questions.iter().any(|q| q.is_some()) || answer.is_some() {
            if param(params, "form").is_some() {
                return Err(
                    "form cannot be combined with a custom question_ar/question_en/question_de triple"
                        .into(),
                );
            }
            let mut rendered: [String; 3] = Default::default();
            for (slot, question) in rendered.iter_mut().zip(questions.iter()) {
                match question {
                    Some(text) if !text.trim().is_empty() => *slot = text.trim().to_string(),
                    _ => {
                        return Err(
                            "custom cross-lingual tasks need non-empty question_ar, question_en, question_de and answer parameters"
                                .into(),
                        )
                    }
                }
            }
            let answer = match answer {
                Some(text) if !text.trim().is_empty() => text.trim().to_string(),
                _ => {
                    return Err(
                        "custom cross-lingual tasks need non-empty question_ar, question_en, question_de and answer parameters"
                            .into(),
                    )
                }
            };
            if rendered[0] == rendered[1]
                || rendered[0] == rendered[2]
                || rendered[1] == rendered[2]
            {
                return Err(
                    "custom cross-lingual questions must be pairwise distinct renderings, not one text repeated"
                        .into(),
                );
            }
            Some((rendered, answer))
        } else {
            None
        };
        Ok(CrosslingualOptions {
            mode,
            form: param(params, "form").map(|s| s.to_string()),
            custom,
        })
    }
}

/// One underlying question selected for pairing: three rendered
/// questions over one shared ideal.
#[derive(Clone, Debug)]
struct Selected {
    form: String,
    questions: [String; 3],
    canonical_question: String,
    ideal: String,
    entry_index: usize,
    pool_size: usize,
    pair_id: String,
}

/// Deterministic pair identifier: FNV-1a (64-bit) over the
/// three rendered questions and the shared ideal, so the same
/// underlying question carries the same `pair_id` however it
/// was reached (rotate seed, fixed-language seed, or variant
/// triple), and different questions differ with overwhelming
/// probability. Engine-private bookkeeping, never prompted.
fn pair_id(questions: &[String; 3], ideal: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    let mut absorb = |text: &str| {
        for byte in text.bytes().chain(std::iter::once(0u8)) {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
    };
    for question in questions {
        absorb(question);
    }
    absorb(ideal);
    format!("xl-{hash:016x}")
}

/// Built-in entries eligible for cross-lingual pairing: the
/// whole trilingual dataset minus the language-bound-answer
/// form (see module docs).
fn eligible_pool(form: Option<&str>) -> Result<Vec<crate::dataset::DatasetEntry>, String> {
    if form == Some(EXCLUDED_FORM) {
        return Err(format!(
            "form {EXCLUDED_FORM:?} is excluded from cross-lingual pairing: its answer is a language-bound word, so it cannot be the shared ideal of Arabic, English and German variants"
        ));
    }
    let mut pool: Vec<crate::dataset::DatasetEntry> = builtin_dataset()
        .into_iter()
        .filter(|entry| entry.form != EXCLUDED_FORM)
        .collect();
    if let Some(form) = form {
        pool.retain(|entry| entry.form == form);
        if pool.is_empty() {
            return Err(format!(
                "no cross-lingual dataset entries with form {form:?}"
            ));
        }
    }
    Ok(pool)
}

/// Number of built-in entries eligible for cross-lingual
/// pairing (all forms except the excluded one).
pub fn builtin_pool_size() -> usize {
    eligible_pool(None).map(|pool| pool.len()).unwrap_or(0)
}

/// Select the underlying question for entry-basis `basis`
/// (pair seed under rotate semantics, seed under fixed
/// semantics): entry `basis mod pool_size`, so consecutive
/// bases walk distinct entries until the pool is exhausted.
fn select(basis: u64, options: &CrosslingualOptions) -> Result<Selected, String> {
    if let Some((questions, answer)) = &options.custom {
        return Ok(Selected {
            form: "custom".into(),
            canonical_question: questions[1].clone(),
            pair_id: pair_id(questions, answer),
            questions: questions.clone(),
            ideal: answer.clone(),
            entry_index: 0,
            pool_size: 1,
        });
    }
    let pool = eligible_pool(options.form.as_deref())?;
    let entry_index = (basis % pool.len() as u64) as usize;
    let pool_size = pool.len();
    let entry = &pool[entry_index];
    let questions = [entry.render(&[0]), entry.render(&[1]), entry.render(&[2])];
    if questions.iter().any(|q| q.trim().is_empty()) || entry.answer.trim().is_empty() {
        return Err("internal error: dataset entry renders an empty question or answer".into());
    }
    if questions[0] == questions[1] || questions[0] == questions[2] || questions[1] == questions[2]
    {
        return Err(format!(
            "internal error: dataset entry {entry_index} does not render three distinct language variants"
        ));
    }
    Ok(Selected {
        form: entry.form.clone(),
        canonical_question: entry.canonical_question(),
        pair_id: pair_id(&questions, &entry.answer),
        questions,
        ideal: entry.answer.clone(),
        entry_index,
        pool_size,
    })
}

/// Build one variant task from a selected underlying question.
fn build_task(
    selected: &Selected,
    variant: usize,
    task_seed: u64,
    pair_seed: u64,
    seed_mode: &str,
    params: &ExtensionParams,
) -> ExtensionTask {
    ExtensionTask {
        extension: "crosslingual-invariance".into(),
        seed: task_seed,
        params: params.clone(),
        prompt: format!("{}\n{}", INSTRUCTIONS[variant], selected.questions[variant]),
        ideal: selected.ideal.clone(),
        unique: true,
        metadata: vec![
            ("pair_id".into(), selected.pair_id.clone()),
            ("language".into(), LANGUAGES[variant].into()),
            ("variant_index".into(), variant.to_string()),
            ("languages".into(), LANGUAGES.join(",")),
            ("pair_seed".into(), pair_seed.to_string()),
            ("seed_mode".into(), seed_mode.into()),
            ("form".into(), selected.form.clone()),
            ("entry_index".into(), selected.entry_index.to_string()),
            ("pool_size".into(), selected.pool_size.to_string()),
            (
                "canonical_question".into(),
                selected.canonical_question.clone(),
            ),
            ("plain_question".into(), selected.questions[variant].clone()),
            ("question_ar".into(), selected.questions[0].clone()),
            ("question_en".into(), selected.questions[1].clone()),
            ("question_de".into(), selected.questions[2].clone()),
            ("plain_answer".into(), selected.ideal.clone()),
        ],
    }
}

/// Paired invariance delta between two variant scores: the
/// absolute verdict difference. Zero iff the verdicts are
/// equal (proven abstractly in `lean/MeasurementAnalysis.lean`);
/// note it says nothing about whether the two *answers* were
/// the same text — both variants can fail with different
/// wrong answers at delta zero.
pub fn invariance_delta(a: &ExtensionScore, b: &ExtensionScore) -> f64 {
    (a.verdict - b.verdict).abs()
}

/// Invariance spread of a variant set (e.g. one triple): the
/// largest minus the smallest verdict. `None` for an empty
/// set, where no spread is defined; zero iff every verdict in
/// the set is equal.
pub fn invariance_spread(scores: &[ExtensionScore]) -> Option<f64> {
    let mut verdicts = scores.iter().map(|s| s.verdict);
    let first = verdicts.next()?;
    let (mut lo, mut hi) = (first, first);
    for verdict in verdicts {
        lo = lo.min(verdict);
        hi = hi.max(verdict);
    }
    Some(hi - lo)
}

/// The cross-lingual invariance extension.
pub struct Crosslingual;

impl Crosslingual {
    /// All three variants (Arabic, English, German, in that
    /// order) of the underlying question at pair seed `seed`:
    /// same `pair_id`, same ideal, three monolingual prompts.
    /// These are exactly the tasks `generate(3*seed)`,
    /// `generate(3*seed+1)`, `generate(3*seed+2)` under default
    /// rotate parameters. A fixed `language=` parameter
    /// contradicts asking for every variant and is rejected.
    pub fn generate_variants(
        &self,
        seed: u64,
        params: &ExtensionParams,
    ) -> Result<Vec<ExtensionTask>, String> {
        let options = CrosslingualOptions::parse(params)?;
        if options.mode != LanguageMode::Rotate {
            return Err(
                "generate_variants emits every language variant; do not pass a fixed language parameter"
                    .into(),
            );
        }
        let selected = select(seed, &options)?;
        let mut tasks = Vec::with_capacity(LANGUAGES.len());
        for variant in 0..LANGUAGES.len() {
            let task_seed = seed
                .checked_mul(3)
                .and_then(|base| base.checked_add(variant as u64))
                .ok_or("pair seed too large: 3*seed+variant overflows u64")?;
            tasks.push(build_task(
                &selected,
                variant,
                task_seed,
                seed,
                "rotate-triple",
                params,
            ));
        }
        Ok(tasks)
    }

    /// One invariance pair: the `lang_a` and `lang_b` variants
    /// (language codes from [`LANGUAGES`], must differ) of the
    /// underlying question at pair seed `seed`, in the order
    /// requested. Both tasks share `pair_id` and ideal.
    pub fn generate_pair(
        &self,
        seed: u64,
        lang_a: &str,
        lang_b: &str,
        params: &ExtensionParams,
    ) -> Result<[ExtensionTask; 2], String> {
        let index = |code: &str| {
            LANGUAGES.iter().position(|l| l == &code).ok_or_else(|| {
                format!(
                    "unknown language {code:?} (expected {})",
                    LANGUAGES.join("|")
                )
            })
        };
        let (a, b) = (index(lang_a)?, index(lang_b)?);
        if a == b {
            return Err(format!(
                "an invariance pair needs two different languages, got {lang_a:?} twice"
            ));
        }
        let variants = self.generate_variants(seed, params)?;
        Ok([variants[a].clone(), variants[b].clone()])
    }
}

impl TaskExtension for Crosslingual {
    fn name(&self) -> &str {
        "crosslingual-invariance"
    }

    fn description(&self) -> &str {
        "same underlying question and same proven ideal rendered in Arabic, English and German variants sharing a pair_id: paired verdict delta measures language-dependence with difficulty held fixed inside the pair"
    }

    fn uniqueness_obligation(&self) -> &str {
        "the ideal is known by construction from the dataset entry (or the user-supplied triple's stated answer), is byte-identical across the Arabic/English/German variants, and scoring is exact string equality with that ideal, so exactly one answer can score verdict 1 in each variant; entries are pairwise distinct, variants of one entry differ in prompt, and batteries are strict-distinct (paired-delta properties in lean/MeasurementAnalysis.lean)"
    }

    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        let options = CrosslingualOptions::parse(params)?;
        let (basis, variant, seed_mode) = match options.mode {
            LanguageMode::Rotate => (seed / 3, (seed % 3) as usize, "rotate-triple"),
            LanguageMode::Fixed(variant) => (seed, variant, "fixed-language"),
        };
        let selected = select(basis, &options)?;
        Ok(build_task(
            &selected, variant, seed, basis, seed_mode, params,
        ))
    }

    /// Specialized certificate: re-select the underlying entry
    /// and rebuild this exact variant; all three questions and
    /// the shared ideal/pair identity must bind.
    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        if !task.unique || task.extension != self.name() {
            return Ok(false);
        }
        let options = CrosslingualOptions::parse(&task.params)?;
        let (basis, variant, seed_mode) = match options.mode {
            LanguageMode::Rotate => (task.seed / 3, (task.seed % 3) as usize, "rotate-triple"),
            LanguageMode::Fixed(variant) => (task.seed, variant, "fixed-language"),
        };
        let selected = select(basis, &options)?;
        let expected = build_task(
            &selected,
            variant,
            task.seed,
            basis,
            seed_mode,
            &task.params,
        );
        Ok(expected == crate::fairness::raw_task(task)
            && selected.questions.iter().all(|q| !q.trim().is_empty())
            && selected.questions[0] != selected.questions[1]
            && selected.questions[0] != selected.questions[2]
            && selected.questions[1] != selected.questions[2]
            && !selected.ideal.trim().is_empty())
    }

    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        let submitted = answer.trim();
        if answer == task.ideal {
            return Ok(ExtensionScore {
                verdict: 1.0,
                content_score: 1.0,
                form_score: 1.0,
                classification: "exact".into(),
                decoded_answer: Some(task.ideal.clone()),
            });
        }
        // Form = exact-answer format compliance: a non-empty
        // single line with the ideal's word count, as the
        // instruction demands. Content = textual similarity
        // to the shared ideal. Neither moves the verdict.
        // Audit 2026-12-20: unknown ink (a symbol that is not
        // alphanumeric, ASCII punctuation, whitespace, or a
        // character of the ideal itself, e.g. `€`/`★`) used to
        // keep form at 1.0 attached to or instead of the ideal;
        // it is not exact-answer format. Whitespace padding
        // around the ideal caps form at 0.99, never 1.0.
        let known_ink = submitted.chars().all(|c| {
            c.is_alphanumeric()
                || c.is_whitespace()
                || c.is_ascii_punctuation()
                || task.ideal.contains(c)
        });
        let form_ok = !submitted.is_empty()
            && known_ink
            && !submitted.contains('\n')
            && submitted.split_whitespace().count() == task.ideal.split_whitespace().count();
        let classification = if submitted.is_empty() {
            "empty"
        } else if form_ok {
            "wrong_answer_right_form"
        } else {
            "wrong_answer_wrong_form"
        };
        Ok(ExtensionScore {
            verdict: 0.0,
            content_score: similarity(submitted, &task.ideal),
            form_score: if form_ok && answer == submitted {
                1.0
            } else if form_ok {
                0.99
            } else {
                0.0
            },
            classification: classification.into(),
            decoded_answer: Some(submitted.to_string()),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::extension::Registry;
    use std::collections::HashSet;

    fn params(pairs: &[(&str, &str)]) -> ExtensionParams {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect()
    }

    #[test]
    fn variants_share_pair_id_and_ideal_differ_in_prompt() {
        for seed in [0u64, 1, 42, 1000] {
            let variants = Crosslingual.generate_variants(seed, &Vec::new()).unwrap();
            assert_eq!(variants.len(), 3);
            let pair_id = variants[0].meta("pair_id").unwrap();
            assert!(pair_id.starts_with("xl-"));
            let mut prompts = HashSet::new();
            for (variant, task) in variants.iter().enumerate() {
                assert_eq!(task.meta("pair_id"), Some(pair_id), "seed {seed}");
                assert_eq!(task.ideal, variants[0].ideal, "seed {seed}");
                assert_eq!(task.meta("language"), Some(LANGUAGES[variant]));
                assert_eq!(
                    task.meta("canonical_question"),
                    variants[0].meta("canonical_question")
                );
                assert!(task.unique);
                assert!(prompts.insert(task.prompt.clone()));
                // Pairing is engine-private: never in the prompt.
                assert!(!task.prompt.contains(pair_id));
                let score = Crosslingual.score(task, &task.ideal).unwrap();
                assert_eq!(score.verdict, 1.0);
                assert_eq!(score.classification, "exact");
            }
            let scores: Vec<ExtensionScore> = variants
                .iter()
                .map(|t| Crosslingual.score(t, &t.ideal).unwrap())
                .collect();
            assert_eq!(invariance_delta(&scores[0], &scores[2]), 0.0);
            assert_eq!(invariance_spread(&scores), Some(0.0));
        }
        // Different underlying questions, different pair ids.
        let a = Crosslingual.generate_variants(0, &Vec::new()).unwrap();
        let b = Crosslingual.generate_variants(1, &Vec::new()).unwrap();
        assert_ne!(a[0].meta("pair_id"), b[0].meta("pair_id"));
    }

    #[test]
    fn rotate_seeds_reproduce_the_variant_triple() {
        let variants = Crosslingual.generate_variants(42, &Vec::new()).unwrap();
        for (variant, task) in variants.iter().enumerate() {
            let regenerated = Crosslingual
                .generate(3 * 42 + variant as u64, &Vec::new())
                .unwrap();
            assert_eq!(&regenerated, task, "variant {variant}");
        }
        // Pair extraction keeps order, pair_id and ideal.
        let pair = Crosslingual
            .generate_pair(42, "de", "ar", &Vec::new())
            .unwrap();
        assert_eq!(pair[0].meta("language"), Some("de"));
        assert_eq!(pair[1].meta("language"), Some("ar"));
        assert_eq!(pair[0].meta("pair_id"), pair[1].meta("pair_id"));
        assert_eq!(pair[0].ideal, pair[1].ideal);
        assert!(Crosslingual
            .generate_pair(42, "ar", "ar", &Vec::new())
            .is_err());
        assert!(Crosslingual
            .generate_pair(42, "ar", "fr", &Vec::new())
            .is_err());
    }

    #[test]
    fn fixed_language_seeds_walk_distinct_entries_same_pair() {
        let mut seen = HashSet::new();
        for seed in 0..24u64 {
            let task = Crosslingual
                .generate(seed, &params(&[("language", "de")]))
                .unwrap();
            assert_eq!(task.meta("language"), Some("de"));
            assert_eq!(task.meta("seed_mode"), Some("fixed-language"));
            assert!(seen.insert((task.prompt.clone(), task.ideal.clone())));
            // Same basis, same underlying question as the triple.
            let variants = Crosslingual.generate_variants(seed, &Vec::new()).unwrap();
            assert_eq!(task.meta("pair_id"), variants[2].meta("pair_id"));
            assert_eq!(task.prompt, variants[2].prompt);
            assert_eq!(task.ideal, variants[2].ideal);
        }
    }

    #[test]
    fn pool_excludes_parity_and_form_filter_works() {
        // 1638 built-in entries minus 78 parity entries.
        assert_eq!(builtin_pool_size(), 1560);
        for seed in 0..60u64 {
            let variants = Crosslingual.generate_variants(seed, &Vec::new()).unwrap();
            assert_ne!(variants[0].meta("form"), Some("parity"));
            let pool: usize = variants[0].meta("pool_size").unwrap().parse().unwrap();
            assert_eq!(pool, builtin_pool_size());
        }
        let variants = Crosslingual
            .generate_variants(7, &params(&[("form", "arithmetic")]))
            .unwrap();
        assert_eq!(variants[0].meta("form"), Some("arithmetic"));
        assert!(variants[0].ideal.parse::<i64>().is_ok());
        // Loud rejections, never silent substitution.
        assert!(Crosslingual
            .generate(1, &params(&[("form", "parity")]))
            .is_err());
        assert!(Crosslingual
            .generate(1, &params(&[("form", "no-such-form")]))
            .is_err());
        assert!(Crosslingual
            .generate(1, &params(&[("language", "fr")]))
            .is_err());
        assert!(Crosslingual
            .generate(1, &params(&[("bogus", "x")]))
            .is_err());
        assert!(Crosslingual
            .generate_variants(1, &params(&[("language", "ar")]))
            .is_err());
    }

    #[test]
    fn custom_triple_shares_one_ideal() {
        let custom = params(&[
            ("question_ar", "ما عاصمة فرنسا؟"),
            ("question_en", "What is the capital of France?"),
            ("question_de", "Was ist die Hauptstadt von Frankreich?"),
            ("answer", "Paris"),
        ]);
        let variants = Crosslingual.generate_variants(5, &custom).unwrap();
        assert!(variants.iter().all(|t| t.ideal == "Paris"));
        assert!(variants
            .iter()
            .all(|t| t.meta("pair_id") == variants[0].meta("pair_id")));
        assert!(variants[0].prompt.contains("ما عاصمة فرنسا؟"));
        assert!(variants[1]
            .prompt
            .contains("What is the capital of France?"));
        assert!(variants[2]
            .prompt
            .contains("Was ist die Hauptstadt von Frankreich?"));
        assert_eq!(variants[0].meta("form"), Some("custom"));
        // Incomplete or degenerate triples are loud errors.
        assert!(Crosslingual
            .generate(1, &params(&[("question_en", "Q?"), ("answer", "A")]))
            .is_err());
        assert!(Crosslingual
            .generate(
                1,
                &params(&[
                    ("question_ar", "same"),
                    ("question_en", "same"),
                    ("question_de", "anders"),
                    ("answer", "A"),
                ]),
            )
            .is_err());
    }

    #[test]
    fn scoring_is_exact_and_delta_separates_verdicts() {
        let variants = Crosslingual.generate_variants(42, &Vec::new()).unwrap();
        let task = &variants[1];
        let exact = Crosslingual.score(task, &task.ideal).unwrap();
        assert_eq!(exact.verdict, 1.0);
        for wrong in [
            format!("{}!", task.ideal),
            "definitely wrong".to_string(),
            String::new(),
            format!("{}\nbecause reasons", task.ideal),
        ] {
            let score = Crosslingual.score(task, &wrong).unwrap();
            assert_eq!(score.verdict, 0.0, "{wrong:?}");
            assert_eq!(invariance_delta(&exact, &score), 1.0);
        }
        let wrong_form = Crosslingual.score(task, "one two three four").unwrap();
        assert_eq!(wrong_form.classification, "wrong_answer_wrong_form");
        assert_eq!(
            Crosslingual.score(task, " ").unwrap().classification,
            "empty"
        );
        // Both variants wrong with different answers: delta is
        // still zero — it compares verdicts, not answer texts.
        let wrong_a = Crosslingual.score(&variants[0], "xxx").unwrap();
        let wrong_b = Crosslingual.score(&variants[2], "yyy").unwrap();
        assert_eq!(invariance_delta(&wrong_a, &wrong_b), 0.0);
        assert_eq!(invariance_spread(&[]), None);
        assert_eq!(
            invariance_spread(&[exact.clone(), wrong_a.clone()]),
            Some(1.0)
        );
    }

    #[test]
    fn rotate_probes_are_pairwise_distinct() {
        let mut seen = HashSet::new();
        for seed in 0..300u64 {
            let task = Crosslingual.generate(seed, &Vec::new()).unwrap();
            assert!(
                seen.insert((task.prompt.clone(), task.ideal.clone())),
                "duplicate at seed {seed}"
            );
        }
    }

    #[test]
    fn registry_contract_validation_and_batteries() {
        // Registered manually here; built-in registration is a
        // one-line addition to Registry::with_builtins in
        // extension.rs (integration point, see module docs).
        let mut registry = Registry::new();
        registry.register(Box::new(Crosslingual)).unwrap();
        let report = registry
            .validate("crosslingual-invariance", 1000, 8)
            .unwrap();
        assert!(report.valid, "{:?}", report.violations);
        // Rotate battery: consecutive triples of one pair each.
        let battery = registry
            .generate_battery("crosslingual-invariance", 3000, 12, &Vec::new(), 64)
            .unwrap();
        assert_eq!(battery.tasks.len(), 12);
        let mut seen = HashSet::new();
        for task in &battery.tasks {
            assert!(seen.insert((task.prompt.clone(), task.ideal.clone())));
            assert!(task.unique);
        }
        for triple in battery.tasks.chunks(3) {
            assert!(triple
                .iter()
                .all(|t| t.meta("pair_id") == triple[0].meta("pair_id")));
            assert!(triple.iter().all(|t| t.ideal == triple[0].ideal));
        }
        // Single-language battery stays strict-distinct too.
        let battery = registry
            .generate_battery(
                "crosslingual-invariance",
                500,
                16,
                &params(&[("language", "ar")]),
                64,
            )
            .unwrap();
        assert_eq!(battery.tasks.len(), 16);
        assert!(battery
            .tasks
            .iter()
            .all(|t| t.meta("language") == Some("ar")));
    }

    fn fingerprint(prompt: &str, ideal: &str) -> String {
        let mut h: u64 = 0xcbf29ce484222325;
        for b in prompt.bytes().chain([0xff]).chain(ideal.bytes()) {
            h ^= u64::from(b);
            h = h.wrapping_mul(0x100000001b3);
        }
        format!("{h:016x}")
    }

    #[test]
    fn unknown_ink_never_keeps_perfect_form() {
        // Audit 2026-12-20: `Paris€`, `€€€€€` and a 100k-char
        // unknown answer all read form 1.0; padding read 1/1.
        let custom = params(&[
            ("question_ar", "q ar?"),
            ("question_en", "q en?"),
            ("question_de", "q de?"),
            ("answer", "Paris"),
        ]);
        let task = Crosslingual.generate_variants(5, &custom).unwrap()[0].clone();
        assert_eq!(fingerprint(&task.prompt, &task.ideal), "4093b1f64b17ef0f");
        let seeded = Crosslingual.generate(42, &Vec::new()).unwrap();
        assert_eq!(
            fingerprint(&seeded.prompt, &seeded.ideal),
            "4ca85c8615eb57df"
        );
        let exact = Crosslingual.score(&task, "Paris").unwrap();
        assert_eq!(
            (exact.verdict, exact.content_score, exact.form_score),
            (1.0, 1.0, 1.0)
        );
        let pad = Crosslingual.score(&task, " Paris \n").unwrap();
        assert_eq!(
            (pad.verdict, pad.content_score, pad.form_score),
            (0.0, 1.0, 0.99)
        );
        for (answer, content) in [
            ("Paris\u{20ac}", 5.0 / 6.0),
            ("\u{20ac}\u{20ac}\u{20ac}\u{20ac}\u{20ac}", 0.0),
            ("well Paris", 0.5),
            ("Paris Paris", 5.0 / 11.0),
            ("Paris\n\u{20ac}", 5.0 / 7.0),
            ("", 0.0),
            ("   ", 0.0),
        ] {
            let s = Crosslingual.score(&task, answer).unwrap();
            assert_eq!(s.verdict, 0.0, "{answer:?}");
            assert!(
                (s.content_score - content).abs() < 1e-12,
                "{answer:?} {} vs {content}",
                s.content_score
            );
            assert_eq!(s.form_score, 0.0, "{answer:?}");
        }
        let huge = Crosslingual
            .score(&task, &"\u{20ac}".repeat(100_000))
            .unwrap();
        assert_eq!(
            (huge.verdict, huge.content_score, huge.form_score),
            (0.0, 0.0, 0.0)
        );
        // A wrong word in exact-answer format keeps form 1.0.
        let wrong = Crosslingual.score(&task, "London").unwrap();
        assert_eq!(wrong.form_score, 1.0);
        assert!(wrong.content_score < 1.0);
        // Corrupt construction is loud, never a panic.
        assert!(Crosslingual
            .generate(1, &params(&[("language", "\u{20ac}")]))
            .is_err());
    }
}
