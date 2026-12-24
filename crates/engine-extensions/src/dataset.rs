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

/// Characters that must never appear in a user question,
/// answer or form label (fortify 2026-12-22): C0/C1/DEL
/// control characters, zero-width and bidi-format characters,
/// the byte-order mark and the soft hyphen. They are invisible
/// or reorder the printed text, so a question carrying one
/// does not print as the text that is scored, an answer
/// carrying one demands reproducing an invisible character,
/// and two visually identical questions could carry different
/// answers past the exact-text ambiguity check. Rejecting
/// them is a fairness gate, not a language restriction:
/// ordinary combining marks (Arabic diacritics, accents) stay
/// legal, so canonically-equivalent spellings (NFC vs NFD)
/// remain distinct exact texts -- a declared residual, since
/// the prompt bytes the model receives do differ.
fn has_forbidden_format_char(text: &str) -> bool {
    text.chars().any(|c| {
        c.is_control()
            || matches!(
                c,
                // Unicode format characters (category Cf) and
                // invisible fillers/joiners.
                '\u{00ad}' // soft hyphen
                    | '\u{034f}' // combining grapheme joiner
                    | '\u{0600}'..='\u{0605}' // Arabic format marks
                    | '\u{061c}' // Arabic letter mark
                    | '\u{06dd}' | '\u{070f}' | '\u{0890}' | '\u{0891}' | '\u{08e2}'
                    | '\u{115f}' | '\u{1160}' // Hangul fillers
                    | '\u{17b4}' | '\u{17b5}' // Khmer inherent aq/aa
                    | '\u{180e}' // Mongolian vowel separator
                    | '\u{200b}'..='\u{200f}' // zero-width + LRM/RLM
                    | '\u{202a}'..='\u{202e}' // bidi embedding/override
                    | '\u{2060}'..='\u{2064}' // word joiner + invisible operators
                    | '\u{2066}'..='\u{206f}' // bidi isolates + deprecated formats
                    | '\u{2800}' // braille blank
                    | '\u{feff}' // BOM / zero-width no-break space
                    | '\u{ffa0}' // halfwidth Hangul filler
                    | '\u{fff9}'..='\u{fffb}' // interlinear annotation anchors
                    | '\u{110bd}' | '\u{110cd}'
                    | '\u{13430}'..='\u{13438}'
                    | '\u{1bca0}'..='\u{1bca3}' // shorthand format controls
                    | '\u{1d173}'..='\u{1d17a}' // musical begin/end marks
                    | '\u{e0001}' // language tag
                    | '\u{e0020}'..='\u{e007f}' // tag characters
            )
    })
}

/// Parse a user question file. Accepted shapes (documented):
/// a JSON array of `{"question": "...", "answer": "..."}` with
/// optional `"form"`, or `{"items": [...]}` wrapping the same.
/// Every entry must have non-empty question and answer;
/// duplicates are rejected loudly so a user file cannot
/// silently shrink the distinct task space.
pub fn parse_user_dataset(text: &str) -> Result<Vec<DatasetEntry>, String> {
    // Audit 2026-12-20 bounds: an unbounded file/entry made
    // pool construction and encoding allocate without limit.
    const MAX_DATASET_BYTES: usize = 64 * 1024 * 1024;
    const MAX_ENTRIES: usize = 1_000_000;
    const MAX_FIELD_BYTES: usize = 64 * 1024;
    if text.len() > MAX_DATASET_BYTES {
        return Err(format!(
            "user dataset of {} bytes exceeds the {MAX_DATASET_BYTES}-byte bound",
            text.len()
        ));
    }
    let value = JsonValue::parse(text).map_err(|e| format!("invalid user dataset JSON: {e}"))?;
    // Duplicate/unknown keys are silent-acceptance hazards:
    // the JSON reader resolves duplicates last-wins, so a
    // repeated "question" quietly replaced the first.
    let check_keys = |pairs: &[(String, JsonValue)], allowed: &[&str], what: &str| {
        let mut seen: Vec<&str> = Vec::new();
        for (key, _) in pairs {
            if seen.contains(&key.as_str()) {
                return Err(format!("{what}: duplicate key {key:?}"));
            }
            seen.push(key.as_str());
            if !allowed.contains(&key.as_str()) {
                return Err(format!(
                    "{what}: unknown key {key:?} (allowed: {})",
                    allowed.join(", ")
                ));
            }
        }
        Ok(())
    };
    if let JsonValue::Obj(pairs) = &value {
        check_keys(pairs, &["items"], "user dataset")?;
    }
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
    if items.len() > MAX_ENTRIES {
        return Err(format!(
            "user dataset has {} entries, above the {MAX_ENTRIES}-entry bound",
            items.len()
        ));
    }
    let mut entries = Vec::with_capacity(items.len());
    let mut seen = HashSet::new();
    // Normalized question -> answer, for ambiguity detection.
    let mut by_question: std::collections::HashMap<String, String> =
        std::collections::HashMap::new();
    for (i, item) in items.iter().enumerate() {
        if let JsonValue::Obj(pairs) = item {
            check_keys(
                pairs,
                &["question", "answer", "form"],
                &format!("user dataset entry {i}"),
            )?;
        }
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
        if question.len() > MAX_FIELD_BYTES || answer.len() > MAX_FIELD_BYTES {
            return Err(format!(
                "user dataset entry {i}: question/answer exceeds the {MAX_FIELD_BYTES}-byte bound"
            ));
        }
        // Audit 2026-12-20: whitespace the token rendering
        // would silently drop or collapse (leading/trailing,
        // tabs, newlines, runs of spaces) made the printed
        // question differ from the user's text without a word.
        // The answer is encoded verbatim, so its edge
        // whitespace would become part of the ideal.
        let rendered = question.split_whitespace().collect::<Vec<_>>().join(" ");
        if rendered != question {
            return Err(format!(
                "user dataset entry {i}: question whitespace would be silently collapsed by rendering; use single spaces"
            ));
        }
        // Fortify 2026-12-22: the answer is separator-encoded
        // by the same split_whitespace word join as the
        // question, so internal answer whitespace runs (double
        // space, tab, newline, NBSP) silently collapsed in the
        // ideal while the stored plain answer kept them: the
        // decoded ideal no longer equalled the known answer,
        // and "a b" / "a  b" / "a\tb" shared one encoded ideal
        // under three distinct plain answers. Same rule as the
        // question; this also subsumes the old edge-whitespace
        // check.
        let rendered_answer = answer.split_whitespace().collect::<Vec<_>>().join(" ");
        if rendered_answer != answer {
            return Err(format!(
                "user dataset entry {i}: answer whitespace would be silently collapsed by encoding; use single spaces"
            ));
        }
        if has_forbidden_format_char(question) || has_forbidden_format_char(answer) {
            return Err(format!(
                "user dataset entry {i}: question/answer contains a control, zero-width or bidi-format character"
            ));
        }
        if !seen.insert((question.to_string(), answer.to_string())) {
            return Err(format!(
                "user dataset entry {i}: duplicate question+answer {question:?}"
            ));
        }
        // One question, two answers: no unique ideal exists,
        // however distinct the pairs look.
        match by_question.get(question) {
            Some(previous) if previous != answer => {
                return Err(format!(
                    "user dataset entry {i}: question {question:?} already has a different answer; no unique ideal"
                ));
            }
            _ => {
                by_question.insert(question.to_string(), answer.to_string());
            }
        }
        // A non-string or blank form used to fall back silently
        // to "custom", mislabelling the measurement branch.
        // Fortify 2026-12-22: a padded/control-bearing form
        // (" geo ", "geo\t") was stored verbatim, so one branch
        // silently split into several labels and form filtering
        // missed entries. The label must be exactly itself:
        // no edge or internal whitespace, no format characters.
        let form = match item.get("form") {
            None => "custom".to_string(),
            Some(v) => match v.as_str() {
                Some(form)
                    if !form.is_empty()
                        && form.len() <= 128
                        && !form.chars().any(|c| c.is_whitespace())
                        && !has_forbidden_format_char(form) =>
                {
                    form.to_string()
                }
                _ => {
                    return Err(format!(
                        "user dataset entry {i}: \"form\" must be a non-empty string of at most 128 bytes with no whitespace or format characters"
                    ))
                }
            },
        };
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
///
/// Fortify 2026-12-22: the old metadata pre-check followed by
/// an unbounded `read_to_string` allocated without limit
/// whenever the metadata length lied or raced -- a character
/// device such as `/dev/zero` (metadata length 0, endless
/// bytes), a file growing between check and read, or a
/// symlink swapped in between. The read itself is now capped
/// at the bound plus one byte, so allocation is bounded by
/// construction and an oversized source is the same loud
/// error as an oversized file. (A FIFO with no writer still
/// blocks in `open`; that is the caller's path choice, and
/// no allocation happens while it blocks.)
pub fn load_user_dataset(path: &str) -> Result<Vec<DatasetEntry>, String> {
    use std::io::Read;
    const MAX_DATASET_BYTES: u64 = 64 * 1024 * 1024;
    let file =
        std::fs::File::open(path).map_err(|e| format!("cannot read user dataset {path:?}: {e}"))?;
    let mut bytes = Vec::new();
    file.take(MAX_DATASET_BYTES + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| format!("cannot read user dataset {path:?}: {e}"))?;
    if bytes.len() as u64 > MAX_DATASET_BYTES {
        return Err(format!(
            "user dataset {path:?} exceeds the {MAX_DATASET_BYTES}-byte bound"
        ));
    }
    let text = String::from_utf8(bytes)
        .map_err(|e| format!("user dataset {path:?} is not valid UTF-8: {e}"))?;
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

    #[test]
    fn audit_user_dataset_ambiguity_and_silent_acceptance() {
        // Fingerprint of the valid built-in set recorded before
        // this audit's fix; enumeration must stay byte-identical.
        let entries = builtin_dataset();
        let h = engine_core::fnv1a_of(entries.iter().flat_map(|entry| {
            entry
                .form
                .bytes()
                .chain([0xff])
                .chain(entry.canonical_question().bytes())
                .chain([0xfe])
                .chain(entry.answer.bytes())
                .chain([0xfd])
                .collect::<Vec<_>>()
        }));
        assert_eq!(entries.len(), 1638);
        assert_eq!(format!("{h:016x}"), "7ff7546539fdc345");

        // Same question, two different answers: no unique ideal.
        assert!(parse_user_dataset(
            r#"[{"question":"capital?","answer":"Paris"},{"question":"capital?","answer":"London"}]"#
        )
        .is_err());
        // Whitespace-normalized duplicates render identically.
        assert!(parse_user_dataset(
            r#"[{"question":"a  b","answer":"x"},{"question":"a b","answer":"x"}]"#
        )
        .is_err());
        // Silent acceptance: non-string/empty form, unknown
        // fields, duplicate JSON keys, wrapper extras.
        for bad in [
            r#"[{"question":"q","answer":"a","form":123}]"#,
            r#"[{"question":"q","answer":"a","form":"  "}]"#,
            r#"[{"question":"q","answer":"a","unique":false}]"#,
            r#"[{"question":"q","question":"q2","answer":"a"}]"#,
            r#"{"items":[{"question":"q","answer":"a"}],"extra":1}"#,
            r#"{"items":[{"question":"q","answer":"a"}],"items":[]}"#,
        ] {
            assert!(parse_user_dataset(bad).is_err(), "{bad}");
        }
        // Whitespace the rendering would silently drop/collapse.
        for bad in [
            r#"[{"question":" q","answer":"a"}]"#,
            r#"[{"question":"q ","answer":"a"}]"#,
            "[{\"question\":\"a\\tb\",\"answer\":\"x\"}]",
            "[{\"question\":\"a\\nb\",\"answer\":\"x\"}]",
            r#"[{"question":"q","answer":" a"}]"#,
            r#"[{"question":"q","answer":"a "}]"#,
        ] {
            assert!(parse_user_dataset(bad).is_err(), "{bad}");
        }
        // Oversized entry refused loudly.
        let huge = format!(
            "[{{\"question\":\"q\",\"answer\":\"{}\"}}]",
            "x".repeat(100_000)
        );
        assert!(parse_user_dataset(&huge).is_err());
        // Valid entries still parse exactly as before.
        let ok =
            parse_user_dataset(r#"[{"question":"ما عاصمة فرنسا؟","answer":"باريس"}]"#).unwrap();
        assert_eq!(ok[0].canonical_question(), "ما عاصمة فرنسا؟");
        assert_eq!(ok[0].answer, "باريس");
        assert_eq!(ok[0].form, "custom");
    }

    #[test]
    fn fortify_answer_whitespace_format_chars_and_form_label_20261222() {
        // Answer whitespace the separator encoding would
        // silently collapse (double space, tab, newline, CR,
        // NBSP): rejected exactly like question whitespace.
        for bad in [
            r#"[{"question":"q","answer":"a  b"}]"#,
            "[{\"question\":\"q\",\"answer\":\"a\\tb\"}]",
            "[{\"question\":\"q\",\"answer\":\"a\\nb\"}]",
            "[{\"question\":\"q\",\"answer\":\"a\\rb\"}]",
            "[{\"question\":\"q\",\"answer\":\"a\\u00a0b\"}]",
        ] {
            assert!(parse_user_dataset(bad).is_err(), "{bad}");
        }
        // Control / zero-width / bidi-format / BOM characters
        // in question or answer: invisible or print-reordering.
        for bad in [
            "[{\"question\":\"cap\\u200bital?\",\"answer\":\"Paris\"}]",
            "[{\"question\":\"cap\\u202eital?\",\"answer\":\"Paris\"}]",
            "[{\"question\":\"cap\\u0000ital?\",\"answer\":\"Paris\"}]",
            "[{\"question\":\"\\ufeffcapital?\",\"answer\":\"Paris\"}]",
            "[{\"question\":\"q\",\"answer\":\"Par\\u200bis\"}]",
            // Visually identical questions, different answers.
            "[{\"question\":\"capital?\",\"answer\":\"Paris\"},{\"question\":\"cap\\u200bital?\",\"answer\":\"London\"}]",
        ] {
            assert!(parse_user_dataset(bad).is_err(), "{bad}");
        }
        // Padded / whitespace- / control-bearing form labels
        // split one branch into several; rejected.
        for bad in [
            r#"[{"question":"q","answer":"a","form":" geo "}]"#,
            "[{\"question\":\"q\",\"answer\":\"a\",\"form\":\"geo\\tx\"}]",
            "[{\"question\":\"q\",\"answer\":\"a\",\"form\":\"geo\\n\"}]",
            "[{\"question\":\"q\",\"answer\":\"a\",\"form\":\"a\\u0000b\"}]",
        ] {
            assert!(parse_user_dataset(bad).is_err(), "{bad}");
        }
        // Valid entries unchanged: single-space multiword
        // answer, Arabic with combining marks, exact form.
        let ok = parse_user_dataset(
            "[{\"question\":\"ما عاصمة فرنسا؟\",\"answer\":\"مدينة باريس\",\"form\":\"geo\"}]",
        )
        .unwrap();
        assert_eq!(ok[0].answer, "مدينة باريس");
        assert_eq!(ok[0].form, "geo");
    }
}
