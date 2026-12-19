//! Built-in question dataset for the mixed-language extension
//! (Mohamed, 2026-12-18): the engine must ship with enough
//! seed questions of its own — about a thousand, distributed
//! across forms — and must also accept a user-supplied data
//! file with their own questions, working with either source
//! or both mixed.
//!
//! The built-in set is *procedurally enumerated* from compact
//! templates plus a trilingual vocabulary, so the source stays
//! small while the enumerated set is large and every entry's
//! answer is known by construction (witness-first, like every
//! engine family). Enumeration is deterministic and index-based:
//! entry `i` is the same on every run, and the enumerated
//! canonical question+answer pairs are pairwise distinct
//! (tested; the counting argument is in
//! `lean/MixedLanguage.lean`).
//!
//! Forms: arithmetic, translation between Arabic/English/
//! German, word reversal, letter counting, first/last letter,
//! number sequences, comparison, parity/doubling/halving.
//!
//! User data format (documented in README/ARCHITECTURE): a JSON
//! array of objects `{"question": "...", "answer": "..."}` with
//! optional `"form"`, or an object `{"items": [...]}` of the
//! same. User entries are plain text (already in whatever
//! language mix the user wrote); the extension encodes them
//! with the separator pattern exactly like built-in entries.

use engine_text::custom::JsonValue;
use std::collections::HashSet;

/// Languages supported by mixed-language rendering, in the
/// order used for per-word language indices. Extensible: add a
/// column to [`VOCAB`] and a name here.
pub const LANGUAGES: [&str; 3] = ["ar", "en", "de"];

/// Language names in each language: `LANG_NAMES[target][spoken]`.
const LANG_NAMES: [[&str; 3]; 3] = [
    ["العربية", "Arabic", "Arabisch"],
    ["الإنجليزية", "English", "Englisch"],
    ["الألمانية", "German", "Deutsch"],
];

/// Trilingual vocabulary: (Arabic, English, German). Every
/// column is pairwise distinct so translation answers are
/// unambiguous; no entry contains a separator glyph.
pub const VOCAB: [(&str, &str, &str); 48] = [
    ("شمس", "sun", "Sonne"),
    ("قمر", "moon", "Mond"),
    ("بحر", "sea", "Meer"),
    ("نهر", "river", "Fluss"),
    ("جبل", "mountain", "Berg"),
    ("شجرة", "tree", "Baum"),
    ("زهرة", "flower", "Blume"),
    ("كتاب", "book", "Buch"),
    ("باب", "door", "Tür"),
    ("نافذة", "window", "Fenster"),
    ("بيت", "house", "Haus"),
    ("مدينة", "city", "Stadt"),
    ("قرية", "village", "Dorf"),
    ("طريق", "road", "Straße"),
    ("جسر", "bridge", "Brücke"),
    ("حديقة", "garden", "Garten"),
    ("سوق", "market", "Markt"),
    ("مدرسة", "school", "Schule"),
    ("مكتبة", "library", "Bibliothek"),
    ("مستشفى", "hospital", "Krankenhaus"),
    ("قطار", "train", "Zug"),
    ("سفينة", "ship", "Schiff"),
    ("طائرة", "plane", "Flugzeug"),
    ("سيارة", "car", "Auto"),
    ("حصان", "horse", "Pferd"),
    ("كلب", "dog", "Hund"),
    ("قطة", "cat", "Katze"),
    ("طائر", "bird", "Vogel"),
    ("سمكة", "fish", "Fisch"),
    ("خبز", "bread", "Brot"),
    ("ماء", "water", "Wasser"),
    ("حليب", "milk", "Milch"),
    ("قهوة", "coffee", "Kaffee"),
    ("شاي", "tea", "Tee"),
    ("سكر", "sugar", "Zucker"),
    ("ملح", "salt", "Salz"),
    ("تفاح", "apple", "Apfel"),
    ("برتقال", "orange", "Orange"),
    ("عنب", "grapes", "Trauben"),
    ("ليمون", "lemon", "Zitrone"),
    ("يد", "hand", "Hand"),
    ("عين", "eye", "Auge"),
    ("قلب", "heart", "Herz"),
    ("رأس", "head", "Kopf"),
    ("وقت", "time", "Zeit"),
    ("يوم", "day", "Tag"),
    ("ليل", "night", "Nacht"),
    ("نجم", "star", "Stern"),
];

/// One word slot of a question: either a word with a form in
/// each language (rendered in the seed-chosen language for that
/// position), or a literal (numbers, operators, a word that
/// must stay in its own language, e.g. the word to translate).
#[derive(Clone, Debug, PartialEq)]
pub enum Token {
    /// Word forms in [`LANGUAGES`] order: [Arabic, English, German].
    Word([String; 3]),
    /// Language-independent literal text.
    Literal(String),
}

impl Token {
    fn word(ar: &str, en: &str, de: &str) -> Token {
        Token::Word([ar.to_string(), en.to_string(), de.to_string()])
    }

    fn lit(text: impl Into<String>) -> Token {
        Token::Literal(text.into())
    }

    /// Render in language index `lang` (literals ignore it).
    pub fn render(&self, lang: usize) -> &str {
        match self {
            Token::Word(forms) => &forms[lang % LANGUAGES.len()],
            Token::Literal(text) => text,
        }
    }

    /// Whether this slot varies by language.
    pub fn is_word(&self) -> bool {
        matches!(self, Token::Word(_))
    }
}

/// One dataset entry: a question as word slots plus its known
/// correct answer. The answer is plain text; the extension
/// encodes it in the task's separator pattern.
#[derive(Clone, Debug, PartialEq)]
pub struct DatasetEntry {
    /// Form family, e.g. `arithmetic`, `translation`, `custom`.
    pub form: String,
    /// Question word slots (mixed-language rendering picks a
    /// language per word slot).
    pub tokens: Vec<Token>,
    /// The one known correct plain answer.
    pub answer: String,
}

impl DatasetEntry {
    /// Render the question with per-word language indices
    /// `langs` (cycled if shorter than the token list).
    pub fn render(&self, langs: &[usize]) -> String {
        self.tokens
            .iter()
            .enumerate()
            .map(|(i, token)| token.render(langs.get(i % langs.len().max(1)).copied().unwrap_or(1)))
            .collect::<Vec<_>>()
            .join(" ")
    }

    /// Canonical rendering: every word in English. Used for
    /// distinctness accounting and metadata.
    pub fn canonical_question(&self) -> String {
        self.render(&[1])
    }
}

fn vocab_word(index: usize, lang: usize) -> &'static str {
    let (ar, en, de) = VOCAB[index % VOCAB.len()];
    [ar, en, de][lang % LANGUAGES.len()]
}

/// Enumerate the built-in dataset deterministically. The set
/// has well over 1000 entries with pairwise-distinct canonical
/// question+answer pairs (asserted in tests); enumeration order
/// is stable, so an index always denotes the same entry.
pub fn builtin_dataset() -> Vec<DatasetEntry> {
    let mut entries: Vec<DatasetEntry> = Vec::new();
    let mut push = |form: &str, tokens: Vec<Token>, answer: String| {
        entries.push(DatasetEntry {
            form: form.to_string(),
            tokens,
            answer,
        });
    };

    // Arithmetic: addition, subtraction, multiplication grids.
    for a in (12..=98).step_by(7) {
        for b in (11..=89).step_by(9) {
            push(
                "arithmetic",
                vec![
                    Token::word("ما", "What", "Was"),
                    Token::word("ناتج", "is", "ist"),
                    Token::lit(a.to_string()),
                    Token::lit("+"),
                    Token::lit(b.to_string()),
                ],
                (a + b).to_string(),
            );
            push(
                "arithmetic",
                vec![
                    Token::word("ما", "What", "Was"),
                    Token::word("ناتج", "is", "ist"),
                    Token::lit(a.to_string()),
                    Token::lit("-"),
                    Token::lit(b.to_string()),
                ],
                (a - b).to_string(),
            );
        }
    }
    for a in 6..=19 {
        for b in 3..=9 {
            push(
                "arithmetic",
                vec![
                    Token::word("احسب", "Compute", "Berechne"),
                    Token::lit(a.to_string()),
                    Token::lit("*"),
                    Token::lit(b.to_string()),
                ],
                (a * b).to_string(),
            );
        }
    }

    // Translation: every vocabulary word, every direction.
    for index in 0..VOCAB.len() {
        for source in 0..3 {
            for (target, names) in LANG_NAMES.iter().enumerate() {
                if source == target {
                    continue;
                }
                push(
                    "translation",
                    vec![
                        Token::word("ترجم", "Translate", "Übersetze"),
                        Token::lit(vocab_word(index, source)),
                        Token::word("إلى", "to", "ins"),
                        Token::Word([
                            names[0].to_string(),
                            names[1].to_string(),
                            names[2].to_string(),
                        ]),
                    ],
                    vocab_word(index, target).to_string(),
                );
            }
        }
    }

    // Word tasks on every vocabulary word in every language:
    // reversal, letter count, first letter, last letter.
    for index in 0..VOCAB.len() {
        for lang in 0..3 {
            let word = vocab_word(index, lang);
            push(
                "reverse",
                vec![
                    Token::word("اعكس", "Reverse", "Kehre"),
                    Token::word("كلمة", "word", "Wort"),
                    Token::lit(word),
                ],
                word.chars().rev().collect(),
            );
            push(
                "letter-count",
                vec![
                    Token::word("كم", "How", "Wie"),
                    Token::word("حرفا", "many", "viele"),
                    Token::word("في", "letters", "Buchstaben"),
                    Token::lit(word),
                ],
                word.chars().count().to_string(),
            );
            push(
                "first-letter",
                vec![
                    Token::word("ما", "What", "Was"),
                    Token::word("أول", "first", "erster"),
                    Token::word("حرف", "letter", "Buchstabe"),
                    Token::word("في", "of", "von"),
                    Token::lit(word),
                ],
                word.chars().next().unwrap().to_string(),
            );
            push(
                "last-letter",
                vec![
                    Token::word("ما", "What", "Was"),
                    Token::word("آخر", "last", "letzter"),
                    Token::word("حرف", "letter", "Buchstabe"),
                    Token::word("في", "of", "von"),
                    Token::lit(word),
                ],
                word.chars().last().unwrap().to_string(),
            );
        }
    }

    // Number sequences: next term of an arithmetic progression.
    for start in (2..=40).step_by(2) {
        for step in 2..=9 {
            let terms: Vec<String> = (0..4).map(|i| (start + i * step).to_string()).collect();
            push(
                "sequence",
                vec![
                    Token::word("ما", "What", "Was"),
                    Token::word("التالي", "next", "nächste"),
                    Token::word("في", "in", "in"),
                    Token::word("المتتالية", "the", "der"),
                    Token::word("الحسابية", "arithmetic", "arithmetischen"),
                    Token::word("ذات", "sequence", "Folge"),
                    Token::word("الفرق", "with", "mit"),
                    Token::word("الثابت", "constant", "konstantem"),
                    Token::word("بين", "difference", "Abstand"),
                    Token::lit(terms.join(",")),
                ],
                (start + 4 * step).to_string(),
            );
        }
    }

    // Comparison: the larger of two numbers.
    for a in (15..=95).step_by(8) {
        for b in (13..=91).step_by(11) {
            if a == b {
                continue;
            }
            push(
                "comparison",
                vec![
                    Token::word("أيهما", "Which", "Welche"),
                    Token::word("أكبر", "larger", "größer"),
                    Token::lit(a.to_string()),
                    Token::word("أم", "or", "oder"),
                    Token::lit(b.to_string()),
                ],
                a.max(b).to_string(),
            );
        }
    }

    // Parity, doubling, halving.
    for n in 3..=80 {
        push(
            "parity",
            vec![
                Token::word("هل", "Is", "Ist"),
                Token::lit(n.to_string()),
                Token::word("زوجي", "even", "gerade"),
                Token::word("أم", "or", "oder"),
                Token::word("فردي", "odd", "ungerade"),
                Token::lit("(answer in English: even or odd)"),
            ],
            if n % 2 == 0 { "even" } else { "odd" }.to_string(),
        );
        push(
            "double",
            vec![
                Token::word("ما", "What", "Was"),
                Token::word("ضعف", "double", "doppelt"),
                Token::lit(n.to_string()),
            ],
            (2 * n).to_string(),
        );
        if n % 2 == 0 {
            push(
                "half",
                vec![
                    Token::word("ما", "What", "Was"),
                    Token::word("نصف", "half", "halb"),
                    Token::lit(n.to_string()),
                ],
                (n / 2).to_string(),
            );
        }
    }

    entries
}

/// Distinct canonical question+answer pairs in a dataset.
pub fn distinct_count(entries: &[DatasetEntry]) -> usize {
    let mut seen = HashSet::new();
    for entry in entries {
        seen.insert((entry.canonical_question(), entry.answer.clone()));
    }
    seen.len()
}

/// Parse a user question file. Accepted shapes (documented):
/// a JSON array of `{"question": "...", "answer": "..."}` with
/// optional `"form"`, or `{"items": [...]}` wrapping the same.
/// Every entry must have non-empty question and answer;
/// duplicates are rejected loudly so a user file cannot
/// silently shrink the distinct task space.
pub fn parse_user_dataset(text: &str) -> Result<Vec<DatasetEntry>, String> {
    let value = JsonValue::parse(text).map_err(|e| format!("invalid user dataset JSON: {e}"))?;
    let items: &[JsonValue] =
        match &value {
            JsonValue::Arr(items) => items,
            JsonValue::Obj(_) => match value.get("items") {
                Some(JsonValue::Arr(items)) => items,
                _ => return Err(
                    "user dataset must be a JSON array of {question, answer} or {\"items\": [...]}"
                        .into(),
                ),
            },
            _ => {
                return Err(
                    "user dataset must be a JSON array of {question, answer} or {\"items\": [...]}"
                        .into(),
                )
            }
        };
    if items.is_empty() {
        return Err("user dataset is empty".into());
    }
    let mut entries = Vec::with_capacity(items.len());
    let mut seen = HashSet::new();
    for (i, item) in items.iter().enumerate() {
        let question = item
            .get("question")
            .and_then(|v| v.as_str())
            .ok_or_else(|| format!("user dataset entry {i}: missing string \"question\""))?;
        let answer = item
            .get("answer")
            .and_then(|v| v.as_str())
            .ok_or_else(|| format!("user dataset entry {i}: missing string \"answer\""))?;
        if question.trim().is_empty() || answer.trim().is_empty() {
            return Err(format!(
                "user dataset entry {i}: question and answer must be non-empty"
            ));
        }
        if !seen.insert((question.to_string(), answer.to_string())) {
            return Err(format!(
                "user dataset entry {i}: duplicate question+answer {question:?}"
            ));
        }
        let form = item
            .get("form")
            .and_then(|v| v.as_str())
            .unwrap_or("custom")
            .to_string();
        entries.push(DatasetEntry {
            form,
            // User text is already in the user's language mix;
            // each whitespace word is a literal slot so the
            // separator encoding still applies letter by letter.
            tokens: question
                .split_whitespace()
                .map(|w| Token::lit(w.to_string()))
                .collect(),
            answer: answer.to_string(),
        });
    }
    Ok(entries)
}

/// Load and parse a user question file from disk.
pub fn load_user_dataset(path: &str) -> Result<Vec<DatasetEntry>, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read user dataset {path:?}: {e}"))?;
    parse_user_dataset(&text)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    #[test]
    fn builtin_dataset_over_1000_distinct() {
        let entries = builtin_dataset();
        assert!(
            entries.len() >= 1000,
            "built-in dataset has {} entries",
            entries.len()
        );
        assert_eq!(
            distinct_count(&entries),
            entries.len(),
            "every enumerated entry must be distinct"
        );
        // Distributed across forms, no single form dominates all.
        let mut by_form: HashMap<&str, usize> = HashMap::new();
        for entry in &entries {
            *by_form.entry(entry.form.as_str()).or_default() += 1;
            assert!(!entry.answer.trim().is_empty());
            assert!(!entry.tokens.is_empty());
        }
        assert!(by_form.len() >= 8, "forms: {by_form:?}");
        for form in [
            "arithmetic",
            "translation",
            "reverse",
            "letter-count",
            "sequence",
            "comparison",
        ] {
            assert!(by_form[form] >= 50, "{form}: {}", by_form[form]);
        }
    }

    #[test]
    fn mixed_rendering_varies_by_language() {
        let entries = builtin_dataset();
        let entry = entries
            .iter()
            .find(|e| e.form == "translation")
            .expect("translation entries exist");
        let arabic = entry.render(&[0]);
        let english = entry.render(&[1]);
        let german = entry.render(&[2]);
        assert_ne!(arabic, english);
        assert_ne!(english, german);
        // Per-word mix differs from every single-language render
        // when the template has at least two word slots.
        let mixed = entry.render(&[0, 1, 2, 0]);
        assert_ne!(mixed, arabic);
        assert_ne!(mixed, english);
    }

    #[test]
    fn user_dataset_parse_and_rejections() {
        let entries = parse_user_dataset(
            r#"[{"question":"ما عاصمة فرنسا؟","answer":"باريس"},
                {"question":"Wie heißt die Hauptstadt?","answer":"Berlin","form":"geo"}]"#,
        )
        .unwrap();
        assert_eq!(entries.len(), 2);
        assert_eq!(entries[1].form, "geo");
        let wrapped = parse_user_dataset(r#"{"items":[{"question":"2+2","answer":"4"}]}"#).unwrap();
        assert_eq!(wrapped.len(), 1);
        assert!(parse_user_dataset("[]").is_err());
        assert!(parse_user_dataset(r#"[{"question":"x"}]"#).is_err());
        assert!(parse_user_dataset(
            r#"[{"question":"x","answer":"y"},{"question":"x","answer":"y"}]"#
        )
        .is_err());
        assert!(parse_user_dataset("not json").is_err());
    }
}
