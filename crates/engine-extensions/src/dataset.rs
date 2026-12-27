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
/// the prompt bytes the model receives do differ. The list
/// covers the Unicode default-ignorable code points
/// (2026-12-24 audit added the variation selectors, Mongolian
/// free variation selectors, Hangul filler U+3164, U+2065 and
/// U+FFF0..U+FFF8, which let visually identical questions
/// carry different answers past the ambiguity check; an emoji
/// presentation selector in a question/answer is therefore
/// rejected, not silently demanded of the model).
///
/// Unicode 15.1 unassigned code points (general category Cn,
/// generated from DerivedGeneralCategory.txt; 707 ranges merged
/// to 707). An unassigned code point has no standard glyph,
/// exactly like the noncharacters and private-use points already
/// rejected above, so it must not distinguish two visually
/// identical questions (next21 audit: 1,410 BMP Cn code points
/// accepted as question distinguishers, e.g. U+0378, U+E0000,
/// U+1BCA4 just past the shorthand-format range). Code points
/// assigned after Unicode 15.1 are therefore also rejected until
/// this table is regenerated -- a typed rejection, never a
/// silent demand on the model.
const UNASSIGNED_RANGES: &[(u32, u32)] = &[
    (0x378, 0x379),
    (0x380, 0x383),
    (0x38B, 0x38B),
    (0x38D, 0x38D),
    (0x3A2, 0x3A2),
    (0x530, 0x530),
    (0x557, 0x558),
    (0x58B, 0x58C),
    (0x590, 0x590),
    (0x5C8, 0x5CF),
    (0x5EB, 0x5EE),
    (0x5F5, 0x5FF),
    (0x70E, 0x70E),
    (0x74B, 0x74C),
    (0x7B2, 0x7BF),
    (0x7FB, 0x7FC),
    (0x82E, 0x82F),
    (0x83F, 0x83F),
    (0x85C, 0x85D),
    (0x85F, 0x85F),
    (0x86B, 0x86F),
    (0x88F, 0x88F),
    (0x892, 0x897),
    (0x984, 0x984),
    (0x98D, 0x98E),
    (0x991, 0x992),
    (0x9A9, 0x9A9),
    (0x9B1, 0x9B1),
    (0x9B3, 0x9B5),
    (0x9BA, 0x9BB),
    (0x9C5, 0x9C6),
    (0x9C9, 0x9CA),
    (0x9CF, 0x9D6),
    (0x9D8, 0x9DB),
    (0x9DE, 0x9DE),
    (0x9E4, 0x9E5),
    (0x9FF, 0xA00),
    (0xA04, 0xA04),
    (0xA0B, 0xA0E),
    (0xA11, 0xA12),
    (0xA29, 0xA29),
    (0xA31, 0xA31),
    (0xA34, 0xA34),
    (0xA37, 0xA37),
    (0xA3A, 0xA3B),
    (0xA3D, 0xA3D),
    (0xA43, 0xA46),
    (0xA49, 0xA4A),
    (0xA4E, 0xA50),
    (0xA52, 0xA58),
    (0xA5D, 0xA5D),
    (0xA5F, 0xA65),
    (0xA77, 0xA80),
    (0xA84, 0xA84),
    (0xA8E, 0xA8E),
    (0xA92, 0xA92),
    (0xAA9, 0xAA9),
    (0xAB1, 0xAB1),
    (0xAB4, 0xAB4),
    (0xABA, 0xABB),
    (0xAC6, 0xAC6),
    (0xACA, 0xACA),
    (0xACE, 0xACF),
    (0xAD1, 0xADF),
    (0xAE4, 0xAE5),
    (0xAF2, 0xAF8),
    (0xB00, 0xB00),
    (0xB04, 0xB04),
    (0xB0D, 0xB0E),
    (0xB11, 0xB12),
    (0xB29, 0xB29),
    (0xB31, 0xB31),
    (0xB34, 0xB34),
    (0xB3A, 0xB3B),
    (0xB45, 0xB46),
    (0xB49, 0xB4A),
    (0xB4E, 0xB54),
    (0xB58, 0xB5B),
    (0xB5E, 0xB5E),
    (0xB64, 0xB65),
    (0xB78, 0xB81),
    (0xB84, 0xB84),
    (0xB8B, 0xB8D),
    (0xB91, 0xB91),
    (0xB96, 0xB98),
    (0xB9B, 0xB9B),
    (0xB9D, 0xB9D),
    (0xBA0, 0xBA2),
    (0xBA5, 0xBA7),
    (0xBAB, 0xBAD),
    (0xBBA, 0xBBD),
    (0xBC3, 0xBC5),
    (0xBC9, 0xBC9),
    (0xBCE, 0xBCF),
    (0xBD1, 0xBD6),
    (0xBD8, 0xBE5),
    (0xBFB, 0xBFF),
    (0xC0D, 0xC0D),
    (0xC11, 0xC11),
    (0xC29, 0xC29),
    (0xC3A, 0xC3B),
    (0xC45, 0xC45),
    (0xC49, 0xC49),
    (0xC4E, 0xC54),
    (0xC57, 0xC57),
    (0xC5B, 0xC5C),
    (0xC5E, 0xC5F),
    (0xC64, 0xC65),
    (0xC70, 0xC76),
    (0xC8D, 0xC8D),
    (0xC91, 0xC91),
    (0xCA9, 0xCA9),
    (0xCB4, 0xCB4),
    (0xCBA, 0xCBB),
    (0xCC5, 0xCC5),
    (0xCC9, 0xCC9),
    (0xCCE, 0xCD4),
    (0xCD7, 0xCDC),
    (0xCDF, 0xCDF),
    (0xCE4, 0xCE5),
    (0xCF0, 0xCF0),
    (0xCF4, 0xCFF),
    (0xD0D, 0xD0D),
    (0xD11, 0xD11),
    (0xD45, 0xD45),
    (0xD49, 0xD49),
    (0xD50, 0xD53),
    (0xD64, 0xD65),
    (0xD80, 0xD80),
    (0xD84, 0xD84),
    (0xD97, 0xD99),
    (0xDB2, 0xDB2),
    (0xDBC, 0xDBC),
    (0xDBE, 0xDBF),
    (0xDC7, 0xDC9),
    (0xDCB, 0xDCE),
    (0xDD5, 0xDD5),
    (0xDD7, 0xDD7),
    (0xDE0, 0xDE5),
    (0xDF0, 0xDF1),
    (0xDF5, 0xE00),
    (0xE3B, 0xE3E),
    (0xE5C, 0xE80),
    (0xE83, 0xE83),
    (0xE85, 0xE85),
    (0xE8B, 0xE8B),
    (0xEA4, 0xEA4),
    (0xEA6, 0xEA6),
    (0xEBE, 0xEBF),
    (0xEC5, 0xEC5),
    (0xEC7, 0xEC7),
    (0xECF, 0xECF),
    (0xEDA, 0xEDB),
    (0xEE0, 0xEFF),
    (0xF48, 0xF48),
    (0xF6D, 0xF70),
    (0xF98, 0xF98),
    (0xFBD, 0xFBD),
    (0xFCD, 0xFCD),
    (0xFDB, 0xFFF),
    (0x10C6, 0x10C6),
    (0x10C8, 0x10CC),
    (0x10CE, 0x10CF),
    (0x1249, 0x1249),
    (0x124E, 0x124F),
    (0x1257, 0x1257),
    (0x1259, 0x1259),
    (0x125E, 0x125F),
    (0x1289, 0x1289),
    (0x128E, 0x128F),
    (0x12B1, 0x12B1),
    (0x12B6, 0x12B7),
    (0x12BF, 0x12BF),
    (0x12C1, 0x12C1),
    (0x12C6, 0x12C7),
    (0x12D7, 0x12D7),
    (0x1311, 0x1311),
    (0x1316, 0x1317),
    (0x135B, 0x135C),
    (0x137D, 0x137F),
    (0x139A, 0x139F),
    (0x13F6, 0x13F7),
    (0x13FE, 0x13FF),
    (0x169D, 0x169F),
    (0x16F9, 0x16FF),
    (0x1716, 0x171E),
    (0x1737, 0x173F),
    (0x1754, 0x175F),
    (0x176D, 0x176D),
    (0x1771, 0x1771),
    (0x1774, 0x177F),
    (0x17DE, 0x17DF),
    (0x17EA, 0x17EF),
    (0x17FA, 0x17FF),
    (0x181A, 0x181F),
    (0x1879, 0x187F),
    (0x18AB, 0x18AF),
    (0x18F6, 0x18FF),
    (0x191F, 0x191F),
    (0x192C, 0x192F),
    (0x193C, 0x193F),
    (0x1941, 0x1943),
    (0x196E, 0x196F),
    (0x1975, 0x197F),
    (0x19AC, 0x19AF),
    (0x19CA, 0x19CF),
    (0x19DB, 0x19DD),
    (0x1A1C, 0x1A1D),
    (0x1A5F, 0x1A5F),
    (0x1A7D, 0x1A7E),
    (0x1A8A, 0x1A8F),
    (0x1A9A, 0x1A9F),
    (0x1AAE, 0x1AAF),
    (0x1ACF, 0x1AFF),
    (0x1B4D, 0x1B4F),
    (0x1B7F, 0x1B7F),
    (0x1BF4, 0x1BFB),
    (0x1C38, 0x1C3A),
    (0x1C4A, 0x1C4C),
    (0x1C89, 0x1C8F),
    (0x1CBB, 0x1CBC),
    (0x1CC8, 0x1CCF),
    (0x1CFB, 0x1CFF),
    (0x1F16, 0x1F17),
    (0x1F1E, 0x1F1F),
    (0x1F46, 0x1F47),
    (0x1F4E, 0x1F4F),
    (0x1F58, 0x1F58),
    (0x1F5A, 0x1F5A),
    (0x1F5C, 0x1F5C),
    (0x1F5E, 0x1F5E),
    (0x1F7E, 0x1F7F),
    (0x1FB5, 0x1FB5),
    (0x1FC5, 0x1FC5),
    (0x1FD4, 0x1FD5),
    (0x1FDC, 0x1FDC),
    (0x1FF0, 0x1FF1),
    (0x1FF5, 0x1FF5),
    (0x1FFF, 0x1FFF),
    (0x2065, 0x2065),
    (0x2072, 0x2073),
    (0x208F, 0x208F),
    (0x209D, 0x209F),
    (0x20C1, 0x20CF),
    (0x20F1, 0x20FF),
    (0x218C, 0x218F),
    (0x2427, 0x243F),
    (0x244B, 0x245F),
    (0x2B74, 0x2B75),
    (0x2B96, 0x2B96),
    (0x2CF4, 0x2CF8),
    (0x2D26, 0x2D26),
    (0x2D28, 0x2D2C),
    (0x2D2E, 0x2D2F),
    (0x2D68, 0x2D6E),
    (0x2D71, 0x2D7E),
    (0x2D97, 0x2D9F),
    (0x2DA7, 0x2DA7),
    (0x2DAF, 0x2DAF),
    (0x2DB7, 0x2DB7),
    (0x2DBF, 0x2DBF),
    (0x2DC7, 0x2DC7),
    (0x2DCF, 0x2DCF),
    (0x2DD7, 0x2DD7),
    (0x2DDF, 0x2DDF),
    (0x2E5E, 0x2E7F),
    (0x2E9A, 0x2E9A),
    (0x2EF4, 0x2EFF),
    (0x2FD6, 0x2FEF),
    (0x3040, 0x3040),
    (0x3097, 0x3098),
    (0x3100, 0x3104),
    (0x3130, 0x3130),
    (0x318F, 0x318F),
    (0x31E4, 0x31EE),
    (0x321F, 0x321F),
    (0xA48D, 0xA48F),
    (0xA4C7, 0xA4CF),
    (0xA62C, 0xA63F),
    (0xA6F8, 0xA6FF),
    (0xA7CB, 0xA7CF),
    (0xA7D2, 0xA7D2),
    (0xA7D4, 0xA7D4),
    (0xA7DA, 0xA7F1),
    (0xA82D, 0xA82F),
    (0xA83A, 0xA83F),
    (0xA878, 0xA87F),
    (0xA8C6, 0xA8CD),
    (0xA8DA, 0xA8DF),
    (0xA954, 0xA95E),
    (0xA97D, 0xA97F),
    (0xA9CE, 0xA9CE),
    (0xA9DA, 0xA9DD),
    (0xA9FF, 0xA9FF),
    (0xAA37, 0xAA3F),
    (0xAA4E, 0xAA4F),
    (0xAA5A, 0xAA5B),
    (0xAAC3, 0xAADA),
    (0xAAF7, 0xAB00),
    (0xAB07, 0xAB08),
    (0xAB0F, 0xAB10),
    (0xAB17, 0xAB1F),
    (0xAB27, 0xAB27),
    (0xAB2F, 0xAB2F),
    (0xAB6C, 0xAB6F),
    (0xABEE, 0xABEF),
    (0xABFA, 0xABFF),
    (0xD7A4, 0xD7AF),
    (0xD7C7, 0xD7CA),
    (0xD7FC, 0xD7FF),
    (0xFA6E, 0xFA6F),
    (0xFADA, 0xFAFF),
    (0xFB07, 0xFB12),
    (0xFB18, 0xFB1C),
    (0xFB37, 0xFB37),
    (0xFB3D, 0xFB3D),
    (0xFB3F, 0xFB3F),
    (0xFB42, 0xFB42),
    (0xFB45, 0xFB45),
    (0xFBC3, 0xFBD2),
    (0xFD90, 0xFD91),
    (0xFDC8, 0xFDCE),
    (0xFDD0, 0xFDEF),
    (0xFE1A, 0xFE1F),
    (0xFE53, 0xFE53),
    (0xFE67, 0xFE67),
    (0xFE6C, 0xFE6F),
    (0xFE75, 0xFE75),
    (0xFEFD, 0xFEFE),
    (0xFF00, 0xFF00),
    (0xFFBF, 0xFFC1),
    (0xFFC8, 0xFFC9),
    (0xFFD0, 0xFFD1),
    (0xFFD8, 0xFFD9),
    (0xFFDD, 0xFFDF),
    (0xFFE7, 0xFFE7),
    (0xFFEF, 0xFFF8),
    (0xFFFE, 0xFFFF),
    (0x1000C, 0x1000C),
    (0x10027, 0x10027),
    (0x1003B, 0x1003B),
    (0x1003E, 0x1003E),
    (0x1004E, 0x1004F),
    (0x1005E, 0x1007F),
    (0x100FB, 0x100FF),
    (0x10103, 0x10106),
    (0x10134, 0x10136),
    (0x1018F, 0x1018F),
    (0x1019D, 0x1019F),
    (0x101A1, 0x101CF),
    (0x101FE, 0x1027F),
    (0x1029D, 0x1029F),
    (0x102D1, 0x102DF),
    (0x102FC, 0x102FF),
    (0x10324, 0x1032C),
    (0x1034B, 0x1034F),
    (0x1037B, 0x1037F),
    (0x1039E, 0x1039E),
    (0x103C4, 0x103C7),
    (0x103D6, 0x103FF),
    (0x1049E, 0x1049F),
    (0x104AA, 0x104AF),
    (0x104D4, 0x104D7),
    (0x104FC, 0x104FF),
    (0x10528, 0x1052F),
    (0x10564, 0x1056E),
    (0x1057B, 0x1057B),
    (0x1058B, 0x1058B),
    (0x10593, 0x10593),
    (0x10596, 0x10596),
    (0x105A2, 0x105A2),
    (0x105B2, 0x105B2),
    (0x105BA, 0x105BA),
    (0x105BD, 0x105FF),
    (0x10737, 0x1073F),
    (0x10756, 0x1075F),
    (0x10768, 0x1077F),
    (0x10786, 0x10786),
    (0x107B1, 0x107B1),
    (0x107BB, 0x107FF),
    (0x10806, 0x10807),
    (0x10809, 0x10809),
    (0x10836, 0x10836),
    (0x10839, 0x1083B),
    (0x1083D, 0x1083E),
    (0x10856, 0x10856),
    (0x1089F, 0x108A6),
    (0x108B0, 0x108DF),
    (0x108F3, 0x108F3),
    (0x108F6, 0x108FA),
    (0x1091C, 0x1091E),
    (0x1093A, 0x1093E),
    (0x10940, 0x1097F),
    (0x109B8, 0x109BB),
    (0x109D0, 0x109D1),
    (0x10A04, 0x10A04),
    (0x10A07, 0x10A0B),
    (0x10A14, 0x10A14),
    (0x10A18, 0x10A18),
    (0x10A36, 0x10A37),
    (0x10A3B, 0x10A3E),
    (0x10A49, 0x10A4F),
    (0x10A59, 0x10A5F),
    (0x10AA0, 0x10ABF),
    (0x10AE7, 0x10AEA),
    (0x10AF7, 0x10AFF),
    (0x10B36, 0x10B38),
    (0x10B56, 0x10B57),
    (0x10B73, 0x10B77),
    (0x10B92, 0x10B98),
    (0x10B9D, 0x10BA8),
    (0x10BB0, 0x10BFF),
    (0x10C49, 0x10C7F),
    (0x10CB3, 0x10CBF),
    (0x10CF3, 0x10CF9),
    (0x10D28, 0x10D2F),
    (0x10D3A, 0x10E5F),
    (0x10E7F, 0x10E7F),
    (0x10EAA, 0x10EAA),
    (0x10EAE, 0x10EAF),
    (0x10EB2, 0x10EFC),
    (0x10F28, 0x10F2F),
    (0x10F5A, 0x10F6F),
    (0x10F8A, 0x10FAF),
    (0x10FCC, 0x10FDF),
    (0x10FF7, 0x10FFF),
    (0x1104E, 0x11051),
    (0x11076, 0x1107E),
    (0x110C3, 0x110CC),
    (0x110CE, 0x110CF),
    (0x110E9, 0x110EF),
    (0x110FA, 0x110FF),
    (0x11135, 0x11135),
    (0x11148, 0x1114F),
    (0x11177, 0x1117F),
    (0x111E0, 0x111E0),
    (0x111F5, 0x111FF),
    (0x11212, 0x11212),
    (0x11242, 0x1127F),
    (0x11287, 0x11287),
    (0x11289, 0x11289),
    (0x1128E, 0x1128E),
    (0x1129E, 0x1129E),
    (0x112AA, 0x112AF),
    (0x112EB, 0x112EF),
    (0x112FA, 0x112FF),
    (0x11304, 0x11304),
    (0x1130D, 0x1130E),
    (0x11311, 0x11312),
    (0x11329, 0x11329),
    (0x11331, 0x11331),
    (0x11334, 0x11334),
    (0x1133A, 0x1133A),
    (0x11345, 0x11346),
    (0x11349, 0x1134A),
    (0x1134E, 0x1134F),
    (0x11351, 0x11356),
    (0x11358, 0x1135C),
    (0x11364, 0x11365),
    (0x1136D, 0x1136F),
    (0x11375, 0x113FF),
    (0x1145C, 0x1145C),
    (0x11462, 0x1147F),
    (0x114C8, 0x114CF),
    (0x114DA, 0x1157F),
    (0x115B6, 0x115B7),
    (0x115DE, 0x115FF),
    (0x11645, 0x1164F),
    (0x1165A, 0x1165F),
    (0x1166D, 0x1167F),
    (0x116BA, 0x116BF),
    (0x116CA, 0x116FF),
    (0x1171B, 0x1171C),
    (0x1172C, 0x1172F),
    (0x11747, 0x117FF),
    (0x1183C, 0x1189F),
    (0x118F3, 0x118FE),
    (0x11907, 0x11908),
    (0x1190A, 0x1190B),
    (0x11914, 0x11914),
    (0x11917, 0x11917),
    (0x11936, 0x11936),
    (0x11939, 0x1193A),
    (0x11947, 0x1194F),
    (0x1195A, 0x1199F),
    (0x119A8, 0x119A9),
    (0x119D8, 0x119D9),
    (0x119E5, 0x119FF),
    (0x11A48, 0x11A4F),
    (0x11AA3, 0x11AAF),
    (0x11AF9, 0x11AFF),
    (0x11B0A, 0x11BFF),
    (0x11C09, 0x11C09),
    (0x11C37, 0x11C37),
    (0x11C46, 0x11C4F),
    (0x11C6D, 0x11C6F),
    (0x11C90, 0x11C91),
    (0x11CA8, 0x11CA8),
    (0x11CB7, 0x11CFF),
    (0x11D07, 0x11D07),
    (0x11D0A, 0x11D0A),
    (0x11D37, 0x11D39),
    (0x11D3B, 0x11D3B),
    (0x11D3E, 0x11D3E),
    (0x11D48, 0x11D4F),
    (0x11D5A, 0x11D5F),
    (0x11D66, 0x11D66),
    (0x11D69, 0x11D69),
    (0x11D8F, 0x11D8F),
    (0x11D92, 0x11D92),
    (0x11D99, 0x11D9F),
    (0x11DAA, 0x11EDF),
    (0x11EF9, 0x11EFF),
    (0x11F11, 0x11F11),
    (0x11F3B, 0x11F3D),
    (0x11F5A, 0x11FAF),
    (0x11FB1, 0x11FBF),
    (0x11FF2, 0x11FFE),
    (0x1239A, 0x123FF),
    (0x1246F, 0x1246F),
    (0x12475, 0x1247F),
    (0x12544, 0x12F8F),
    (0x12FF3, 0x12FFF),
    (0x13456, 0x143FF),
    (0x14647, 0x167FF),
    (0x16A39, 0x16A3F),
    (0x16A5F, 0x16A5F),
    (0x16A6A, 0x16A6D),
    (0x16ABF, 0x16ABF),
    (0x16ACA, 0x16ACF),
    (0x16AEE, 0x16AEF),
    (0x16AF6, 0x16AFF),
    (0x16B46, 0x16B4F),
    (0x16B5A, 0x16B5A),
    (0x16B62, 0x16B62),
    (0x16B78, 0x16B7C),
    (0x16B90, 0x16E3F),
    (0x16E9B, 0x16EFF),
    (0x16F4B, 0x16F4E),
    (0x16F88, 0x16F8E),
    (0x16FA0, 0x16FDF),
    (0x16FE5, 0x16FEF),
    (0x16FF2, 0x16FFF),
    (0x187F8, 0x187FF),
    (0x18CD6, 0x18CFF),
    (0x18D09, 0x1AFEF),
    (0x1AFF4, 0x1AFF4),
    (0x1AFFC, 0x1AFFC),
    (0x1AFFF, 0x1AFFF),
    (0x1B123, 0x1B131),
    (0x1B133, 0x1B14F),
    (0x1B153, 0x1B154),
    (0x1B156, 0x1B163),
    (0x1B168, 0x1B16F),
    (0x1B2FC, 0x1BBFF),
    (0x1BC6B, 0x1BC6F),
    (0x1BC7D, 0x1BC7F),
    (0x1BC89, 0x1BC8F),
    (0x1BC9A, 0x1BC9B),
    (0x1BCA4, 0x1CEFF),
    (0x1CF2E, 0x1CF2F),
    (0x1CF47, 0x1CF4F),
    (0x1CFC4, 0x1CFFF),
    (0x1D0F6, 0x1D0FF),
    (0x1D127, 0x1D128),
    (0x1D1EB, 0x1D1FF),
    (0x1D246, 0x1D2BF),
    (0x1D2D4, 0x1D2DF),
    (0x1D2F4, 0x1D2FF),
    (0x1D357, 0x1D35F),
    (0x1D379, 0x1D3FF),
    (0x1D455, 0x1D455),
    (0x1D49D, 0x1D49D),
    (0x1D4A0, 0x1D4A1),
    (0x1D4A3, 0x1D4A4),
    (0x1D4A7, 0x1D4A8),
    (0x1D4AD, 0x1D4AD),
    (0x1D4BA, 0x1D4BA),
    (0x1D4BC, 0x1D4BC),
    (0x1D4C4, 0x1D4C4),
    (0x1D506, 0x1D506),
    (0x1D50B, 0x1D50C),
    (0x1D515, 0x1D515),
    (0x1D51D, 0x1D51D),
    (0x1D53A, 0x1D53A),
    (0x1D53F, 0x1D53F),
    (0x1D545, 0x1D545),
    (0x1D547, 0x1D549),
    (0x1D551, 0x1D551),
    (0x1D6A6, 0x1D6A7),
    (0x1D7CC, 0x1D7CD),
    (0x1DA8C, 0x1DA9A),
    (0x1DAA0, 0x1DAA0),
    (0x1DAB0, 0x1DEFF),
    (0x1DF1F, 0x1DF24),
    (0x1DF2B, 0x1DFFF),
    (0x1E007, 0x1E007),
    (0x1E019, 0x1E01A),
    (0x1E022, 0x1E022),
    (0x1E025, 0x1E025),
    (0x1E02B, 0x1E02F),
    (0x1E06E, 0x1E08E),
    (0x1E090, 0x1E0FF),
    (0x1E12D, 0x1E12F),
    (0x1E13E, 0x1E13F),
    (0x1E14A, 0x1E14D),
    (0x1E150, 0x1E28F),
    (0x1E2AF, 0x1E2BF),
    (0x1E2FA, 0x1E2FE),
    (0x1E300, 0x1E4CF),
    (0x1E4FA, 0x1E7DF),
    (0x1E7E7, 0x1E7E7),
    (0x1E7EC, 0x1E7EC),
    (0x1E7EF, 0x1E7EF),
    (0x1E7FF, 0x1E7FF),
    (0x1E8C5, 0x1E8C6),
    (0x1E8D7, 0x1E8FF),
    (0x1E94C, 0x1E94F),
    (0x1E95A, 0x1E95D),
    (0x1E960, 0x1EC70),
    (0x1ECB5, 0x1ED00),
    (0x1ED3E, 0x1EDFF),
    (0x1EE04, 0x1EE04),
    (0x1EE20, 0x1EE20),
    (0x1EE23, 0x1EE23),
    (0x1EE25, 0x1EE26),
    (0x1EE28, 0x1EE28),
    (0x1EE33, 0x1EE33),
    (0x1EE38, 0x1EE38),
    (0x1EE3A, 0x1EE3A),
    (0x1EE3C, 0x1EE41),
    (0x1EE43, 0x1EE46),
    (0x1EE48, 0x1EE48),
    (0x1EE4A, 0x1EE4A),
    (0x1EE4C, 0x1EE4C),
    (0x1EE50, 0x1EE50),
    (0x1EE53, 0x1EE53),
    (0x1EE55, 0x1EE56),
    (0x1EE58, 0x1EE58),
    (0x1EE5A, 0x1EE5A),
    (0x1EE5C, 0x1EE5C),
    (0x1EE5E, 0x1EE5E),
    (0x1EE60, 0x1EE60),
    (0x1EE63, 0x1EE63),
    (0x1EE65, 0x1EE66),
    (0x1EE6B, 0x1EE6B),
    (0x1EE73, 0x1EE73),
    (0x1EE78, 0x1EE78),
    (0x1EE7D, 0x1EE7D),
    (0x1EE7F, 0x1EE7F),
    (0x1EE8A, 0x1EE8A),
    (0x1EE9C, 0x1EEA0),
    (0x1EEA4, 0x1EEA4),
    (0x1EEAA, 0x1EEAA),
    (0x1EEBC, 0x1EEEF),
    (0x1EEF2, 0x1EFFF),
    (0x1F02C, 0x1F02F),
    (0x1F094, 0x1F09F),
    (0x1F0AF, 0x1F0B0),
    (0x1F0C0, 0x1F0C0),
    (0x1F0D0, 0x1F0D0),
    (0x1F0F6, 0x1F0FF),
    (0x1F1AE, 0x1F1E5),
    (0x1F203, 0x1F20F),
    (0x1F23C, 0x1F23F),
    (0x1F249, 0x1F24F),
    (0x1F252, 0x1F25F),
    (0x1F266, 0x1F2FF),
    (0x1F6D8, 0x1F6DB),
    (0x1F6ED, 0x1F6EF),
    (0x1F6FD, 0x1F6FF),
    (0x1F777, 0x1F77A),
    (0x1F7DA, 0x1F7DF),
    (0x1F7EC, 0x1F7EF),
    (0x1F7F1, 0x1F7FF),
    (0x1F80C, 0x1F80F),
    (0x1F848, 0x1F84F),
    (0x1F85A, 0x1F85F),
    (0x1F888, 0x1F88F),
    (0x1F8AE, 0x1F8AF),
    (0x1F8B2, 0x1F8FF),
    (0x1FA54, 0x1FA5F),
    (0x1FA6E, 0x1FA6F),
    (0x1FA7D, 0x1FA7F),
    (0x1FA89, 0x1FA8F),
    (0x1FABE, 0x1FABE),
    (0x1FAC6, 0x1FACD),
    (0x1FADC, 0x1FADF),
    (0x1FAE9, 0x1FAEF),
    (0x1FAF9, 0x1FAFF),
    (0x1FB93, 0x1FB93),
    (0x1FBCB, 0x1FBEF),
    (0x1FBFA, 0x1FFFF),
    (0x2A6E0, 0x2A6FF),
    (0x2B73A, 0x2B73F),
    (0x2B81E, 0x2B81F),
    (0x2CEA2, 0x2CEAF),
    (0x2EBE1, 0x2EBEF),
    (0x2EE5E, 0x2F7FF),
    (0x2FA1E, 0x2FFFF),
    (0x3134B, 0x3134F),
    (0x323B0, 0xE0000),
    (0xE0002, 0xE001F),
    (0xE0080, 0xE00FF),
    (0xE01F0, 0xEFFFF),
    (0xFFFFE, 0xFFFFF),
    (0x10FFFE, 0x10FFFF),
];

fn is_unassigned(c: char) -> bool {
    let cp = c as u32;
    UNASSIGNED_RANGES
        .binary_search_by(|&(lo, hi)| {
            if cp < lo {
                std::cmp::Ordering::Greater
            } else if cp > hi {
                std::cmp::Ordering::Less
            } else {
                std::cmp::Ordering::Equal
            }
        })
        .is_ok()
}

fn has_forbidden_format_char(text: &str) -> bool {
    text.chars().any(|c| {
        is_unassigned(c)
            || c.is_control()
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
                    | '\u{180b}'..='\u{180f}' // Mongolian variation selectors + vowel separator
                    | '\u{200b}'..='\u{200f}' // zero-width + LRM/RLM
                    | '\u{202a}'..='\u{202e}' // bidi embedding/override
                    | '\u{2060}'..='\u{206f}' // word joiner + invisible operators + bidi isolates
                    | '\u{2800}' // braille blank
                    | '\u{3164}' // Hangul filler
                    | '\u{fe00}'..='\u{fe0f}' // variation selectors
                    | '\u{feff}' // BOM / zero-width no-break space
                    | '\u{ffa0}' // halfwidth Hangul filler
                    | '\u{fff0}'..='\u{fffb}' // specials + interlinear annotation anchors
                    | '\u{110bd}' | '\u{110cd}'
                    | '\u{13430}'..='\u{1343f}'
                    | '\u{1bca0}'..='\u{1bca3}' // shorthand format controls
                    | '\u{1d173}'..='\u{1d17a}' // musical begin/end marks
                    | '\u{e0001}' // language tag
                    | '\u{e0020}'..='\u{e007f}' // tag characters
                    | '\u{e0100}'..='\u{e01ef}' // variation selectors supplement
                    // Noncharacters and private-use code points
                    // (next18 audit: accepted 8/8 as question
                    // distinguishers; they have no standard glyph,
                    // so the printed question need not show them).
                    // Compatibility/homoglyph spellings stay legal
                    // like NFC/NFD: a declared residual.
                    | '\u{fdd0}'..='\u{fdef}'
                    | '\u{fffe}' | '\u{ffff}'
                    | '\u{1fffe}' | '\u{1ffff}' | '\u{2fffe}' | '\u{2ffff}'
                    | '\u{3fffe}' | '\u{3ffff}' | '\u{4fffe}' | '\u{4ffff}'
                    | '\u{5fffe}' | '\u{5ffff}' | '\u{6fffe}' | '\u{6ffff}'
                    | '\u{7fffe}' | '\u{7ffff}' | '\u{8fffe}' | '\u{8ffff}'
                    | '\u{9fffe}' | '\u{9ffff}' | '\u{afffe}' | '\u{affff}'
                    | '\u{bfffe}' | '\u{bffff}' | '\u{cfffe}' | '\u{cffff}'
                    | '\u{dfffe}' | '\u{dffff}' | '\u{efffe}' | '\u{effff}'
                    | '\u{ffffe}' | '\u{fffff}' | '\u{10fffe}' | '\u{10ffff}'
                    | '\u{e000}'..='\u{f8ff}' // private use
                    | '\u{f0000}'..='\u{ffffd}' // supplementary private use A
                    | '\u{100000}'..='\u{10fffd}' // supplementary private use B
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

    #[test]
    fn audit_default_ignorable_chars_20261224() {
        // Default-ignorable code points the 2026-12-22 list
        // missed: each let a visually identical question carry
        // a different answer (accepted before this fix).
        for ch in [
            '\u{fe0f}',  // variation selector-16
            '\u{180b}',  // Mongolian free variation selector
            '\u{3164}',  // Hangul filler
            '\u{fff0}',  // special
            '\u{e0100}', // variation selector supplement
            '\u{2065}',  // unassigned format gap
        ] {
            let text = format!(
                "[{{\"question\":\"capital?\",\"answer\":\"Paris\"}},\
                 {{\"question\":\"capital{ch}?\",\"answer\":\"London\"}}]"
            );
            assert!(parse_user_dataset(&text).is_err(), "U+{:04X}", ch as u32);
            let text = format!("[{{\"question\":\"q\",\"answer\":\"Par{ch}is\"}}]");
            assert!(parse_user_dataset(&text).is_err(), "U+{:04X}", ch as u32);
        }
        // Ordinary combining marks stay legal (Arabic tanwin).
        let ok = parse_user_dataset("[{\"question\":\"كتابٌ\",\"answer\":\"book\"}]").unwrap();
        assert_eq!(ok[0].answer, "book");
        // Deep nesting is a typed parse error, not a stack abort
        // (parser depth cap, exercised through this surface).
        let deep = "[".repeat(100_000) + &"]".repeat(100_000);
        assert!(parse_user_dataset(&deep).is_err());
    }

    #[test]
    fn audit_noncharacter_private_use_20261225() {
        for ch in [
            '\u{fdd0}',
            '\u{fffe}',
            '\u{ffff}',
            '\u{e000}',
            '\u{f8ff}',
            '\u{10fffe}',
            '\u{f0000}',
            '\u{100000}',
            // next20: hieroglyph format controls are Cf through
            // U+1343F; U+13439..U+1343F were accepted before.
            '\u{13439}',
            '\u{1343f}',
            // next21: unassigned code points (Cn) have no glyph
            // and were accepted as distinguishers (1,410 in BMP).
            '\u{0378}',
            '\u{1bca4}',
            '\u{e0000}',
            '\u{e01f0}',
        ] {
            let text = format!(
                "[{{\"question\":\"capital?\",\"answer\":\"Paris\"}},\
                 {{\"question\":\"capital{ch}?\",\"answer\":\"London\"}}]"
            );
            assert!(parse_user_dataset(&text).is_err(), "U+{:04X}", ch as u32);
        }
        // Ordinary emoji / accented text stays legal.
        assert!(
            parse_user_dataset("[{\"question\":\"caf\u{e9} \u{2615}?\",\"answer\":\"x\"}]").is_ok()
        );
    }
}
