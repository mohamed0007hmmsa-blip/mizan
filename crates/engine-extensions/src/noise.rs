//! Noisy-channel tasks (Mohamed, 2026-12-18): the engine asks a
//! question but sends it obfuscated — symbols interleaved between
//! the letters in a specified pattern. The model must understand
//! the language, decode the pattern, answer, and encode the
//! answer back interleaved with the same noise pattern at exact
//! required precision. That measures linguistic understanding,
//! generative encoding and creativity within a rule in one task.
//!
//! Encoding. Content characters are emitted in order; after each
//! content character except the last of a word, a noise run is
//! inserted. The run length and symbols are a deterministic
//! function of the gap index and the seed-derived pattern:
//! * `fixed` — one symbol, `density` copies per gap;
//! * `alternating` — symbols cycle through a seed-shuffled
//!   alphabet, `density` per gap;
//! * `runs` — one symbol, run length `density + (gap mod 3)`;
//! * `mirrored` — run lengths follow the mirrored block
//!   `[d, d+1, d+2, d+1]` repeating, one symbol;
//! * `permutation` — content letters/digits are mapped through a
//!   seed-derived alphabet permutation (stated in the prompt),
//!   plus a fixed noise symbol per gap.
//!
//! Unique decodability is proven in `lean/NoiseChannel.lean`:
//! decoding is positional (take a content character, skip the
//! known run, repeat), so `decode(encode(x)) = x` and encoding
//! is injective; the ideal encoded answer is therefore the only
//! answer that can score verdict 1.0. For fairness the engine
//! additionally rejects content containing a noise symbol in use
//! (mathematically decodable, visually ambiguous), loudly.
//!
//! Scoring separates knowing from encoding: exact ideal, right
//! answer in wrong encoding, wrong answer in right encoding, or
//! both wrong — with content/form scores alongside the verdict.
//!
//! Difficulty axes: noise `density` (1..=4), `style`, `language`
//! (`en`/`ar`/`de`), question `kind` (`arithmetic`/`reverse`, or
//! a custom `question`+`answer` pair with known correct answer).

use crate::extension::{
    param, reject_unknown_params, ExtensionParams, ExtensionScore, ExtensionTask, TaskExtension,
};
use engine_core::pyrng::PyRandom;

/// Noise symbols available to patterns. Content containing a
/// symbol actually in use is rejected at generation.
// '+' and '*' are excluded: generated arithmetic questions use
// them as operators, and content must stay disjoint from noise.
const SYMBOL_POOL: [char; 12] = ['#', '%', '@', '&', '~', '^', '=', '|', '<', '>', '!', '$'];

/// Word bank for generated reverse tasks, per language.
const WORDS_EN: [&str; 8] = [
    "mirror", "garden", "planet", "silver", "bridge", "window", "harbor", "meadow",
];
const WORDS_DE: [&str; 8] = [
    "spiegel", "garten", "planet", "silber", "brücke", "fenster", "hafen", "wiese",
];
const WORDS_AR: [&str; 8] = [
    "مرآة",
    "حديقة",
    "كوكب",
    "فضة",
    "جسر",
    "نافذة",
    "ميناء",
    "مرج",
];

/// Noise pattern style.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Style {
    Fixed,
    Alternating,
    Runs,
    Mirrored,
    Permutation,
}

impl Style {
    fn parse(text: &str) -> Result<Style, String> {
        match text {
            "fixed" => Ok(Style::Fixed),
            "alternating" => Ok(Style::Alternating),
            "runs" => Ok(Style::Runs),
            "mirrored" => Ok(Style::Mirrored),
            "permutation" => Ok(Style::Permutation),
            other => Err(format!(
                "unknown noise style {other:?} (expected fixed|alternating|runs|mirrored|permutation)"
            )),
        }
    }

    fn name(self) -> &'static str {
        match self {
            Style::Fixed => "fixed",
            Style::Alternating => "alternating",
            Style::Runs => "runs",
            Style::Mirrored => "mirrored",
            Style::Permutation => "permutation",
        }
    }
}

/// Parsed, validated noise-channel options.
#[derive(Clone, Debug)]
struct NoiseOptions {
    style: Style,
    density: usize,
    language: String,
    kind: String,
    question: Option<String>,
    answer: Option<String>,
}

impl NoiseOptions {
    fn parse(params: &ExtensionParams) -> Result<NoiseOptions, String> {
        reject_unknown_params(
            params,
            &["style", "density", "language", "kind", "question", "answer"],
            "noise-channel",
        )?;
        let style = Style::parse(param(params, "style").unwrap_or("alternating"))?;
        let density: usize = param(params, "density")
            .unwrap_or("2")
            .parse()
            .map_err(|_| "density must be an integer in 1..=4".to_string())?;
        if !(1..=4).contains(&density) {
            return Err(format!("density {density} out of range 1..=4"));
        }
        let language = param(params, "language").unwrap_or("en").to_string();
        if !matches!(language.as_str(), "en" | "ar" | "de") {
            return Err(format!("unknown language {language:?} (expected en|ar|de)"));
        }
        let question = param(params, "question").map(|s| s.to_string());
        let answer = param(params, "answer").map(|s| s.to_string());
        let kind = match (&question, &answer) {
            (Some(_), Some(_)) => "custom".to_string(),
            (None, None) => {
                let kind = param(params, "kind").unwrap_or("arithmetic").to_string();
                if !matches!(kind.as_str(), "arithmetic" | "reverse") {
                    return Err(format!(
                        "unknown kind {kind:?} (expected arithmetic|reverse, or question+answer)"
                    ));
                }
                kind
            }
            _ => return Err("custom noise tasks need both question and answer parameters".into()),
        };
        Ok(NoiseOptions {
            style,
            density,
            language,
            kind,
            question,
            answer,
        })
    }
}

/// Seed-derived noise pattern: which symbols, in which order,
/// and (for the permutation style) the alphabet mapping.
#[derive(Clone, Debug)]
struct NoisePattern {
    style: Style,
    density: usize,
    symbols: Vec<char>,
    /// Letter/digit permutation as (plain, encoded) pairs.
    permutation: Vec<(char, char)>,
}

impl NoisePattern {
    fn derive(seed: u64, style: Style, density: usize) -> NoisePattern {
        // Domain-separated seed: pattern choice must not correlate
        // with question choice drawn from the same seed.
        let mut rng = PyRandom::new(seed ^ 0x4E4F_4953_455F_4348);
        let mut symbols: Vec<char> = SYMBOL_POOL.to_vec();
        rng.shuffle(&mut symbols);
        let permutation = if style == Style::Permutation {
            let mut pairs = Vec::new();
            for alphabet in ["abcdefghijklmnopqrstuvwxyz", "0123456789"] {
                let plain: Vec<char> = alphabet.chars().collect();
                let mut encoded = plain.clone();
                rng.shuffle(&mut encoded);
                pairs.extend(plain.into_iter().zip(encoded));
            }
            pairs
        } else {
            Vec::new()
        };
        NoisePattern {
            style,
            density,
            symbols,
            permutation,
        }
    }

    /// Symbols actually emitted by this pattern.
    fn symbols_in_use(&self) -> Vec<char> {
        match self.style {
            Style::Alternating => self.symbols.clone(),
            _ => vec![self.symbols[0]],
        }
    }

    /// Noise run length at gap `gap` (0-based, counted across
    /// the whole text, spaces excluded).
    fn run_length(&self, gap: usize) -> usize {
        match self.style {
            Style::Fixed | Style::Alternating | Style::Permutation => self.density,
            Style::Runs => self.density + gap % 3,
            Style::Mirrored => {
                let block = [
                    self.density,
                    self.density + 1,
                    self.density + 2,
                    self.density + 1,
                ];
                block[gap % block.len()]
            }
        }
    }

    /// The noise characters emitted at gap `gap`.
    fn noise_at(&self, gap: usize) -> Vec<char> {
        let length = self.run_length(gap);
        match self.style {
            Style::Alternating => (0..length)
                .map(|j| self.symbols[(gap * self.density + j) % self.symbols.len()])
                .collect(),
            _ => vec![self.symbols[0]; length],
        }
    }

    fn map_char(&self, c: char) -> Result<char, String> {
        if self.style != Style::Permutation {
            return Ok(c);
        }
        if c.is_ascii_lowercase() || c.is_ascii_digit() {
            Ok(self
                .permutation
                .iter()
                .find(|(plain, _)| *plain == c)
                .map(|(_, encoded)| *encoded)
                .unwrap_or(c))
        } else if c.is_ascii_uppercase() {
            let lower = c.to_ascii_lowercase();
            Ok(self
                .permutation
                .iter()
                .find(|(plain, _)| *plain == lower)
                .map(|(_, encoded)| encoded.to_ascii_uppercase())
                .unwrap_or(c))
        } else if c.is_alphabetic() {
            Err(format!(
                "permutation style cannot encode letter {c:?}: only Latin letters and digits are permuted; use another style for this language"
            ))
        } else {
            Ok(c)
        }
    }

    fn unmap_char(&self, c: char) -> char {
        if self.style != Style::Permutation {
            return c;
        }
        if c.is_ascii_lowercase() || c.is_ascii_digit() {
            self.permutation
                .iter()
                .find(|(_, encoded)| *encoded == c)
                .map(|(plain, _)| *plain)
                .unwrap_or(c)
        } else if c.is_ascii_uppercase() {
            let lower = c.to_ascii_lowercase();
            self.permutation
                .iter()
                .find(|(_, encoded)| *encoded == lower)
                .map(|(plain, _)| plain.to_ascii_uppercase())
                .unwrap_or(c)
        } else {
            c
        }
    }

    /// Encode plain text: words joined by single spaces, noise
    /// runs interleaved between the characters of each word.
    fn encode(&self, text: &str) -> Result<String, String> {
        let mut out = String::new();
        let mut gap = 0usize;
        for (word_index, word) in text.split_whitespace().enumerate() {
            if word_index > 0 {
                out.push(' ');
            }
            let chars: Vec<char> = word.chars().collect();
            for (i, c) in chars.iter().enumerate() {
                out.push(self.map_char(*c)?);
                if i + 1 < chars.len() {
                    out.extend(self.noise_at(gap));
                    gap += 1;
                }
            }
        }
        Ok(out)
    }

    /// Positional decode: take a content character, skip the
    /// known noise run, repeat. Returns the decoded text and
    /// whether the length structure was exactly well-formed.
    fn decode(&self, text: &str) -> (String, bool) {
        let mut words = Vec::new();
        let mut gap = 0usize;
        let mut well_formed = true;
        for word in text.split_whitespace() {
            let chars: Vec<char> = word.chars().collect();
            let mut decoded = String::new();
            let mut i = 0usize;
            while i < chars.len() {
                decoded.push(self.unmap_char(chars[i]));
                i += 1;
                if i < chars.len() {
                    let run = self.run_length(gap);
                    gap += 1;
                    if i + run >= chars.len() {
                        // Noise run must be followed by content;
                        // a text ending inside (or exactly at the
                        // end of) a run is malformed. Recover the
                        // remaining characters as content so the
                        // diagnostic still shows what was meant.
                        well_formed = false;
                        for c in &chars[i..] {
                            decoded.push(self.unmap_char(*c));
                        }
                        i = chars.len();
                    } else {
                        i += run;
                    }
                }
            }
            words.push(decoded);
        }
        (words.join(" "), well_formed)
    }

    /// Lenient decode for diagnostics: strip every noise symbol
    /// in use and unmap. Catches a right answer sent plain or
    /// with the wrong pattern.
    fn decode_stripped(&self, text: &str) -> String {
        let symbols = self.symbols_in_use();
        text.chars()
            .filter(|c| !symbols.contains(c))
            .map(|c| self.unmap_char(c))
            .collect::<String>()
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
    }

    /// Human-readable rule, stated in the prompt so the task is
    /// fully specified: the model is told the pattern exactly.
    fn rule_text(&self, language: &str) -> String {
        let symbol = self.symbols[0];
        let d = self.density;
        let base = match (self.style, language) {
            (Style::Fixed, "ar") => format!(
                "بين كل رمزين متتاليين داخل المقطع المفصول بمسافة (حروف أو أرقام أو علامات ترقيم) يوجد الرمز {symbol} مكررًا {d} مرة"
            ),
            (Style::Fixed, "de") => format!(
                "zwischen je zwei Zeichen eines durch Leerzeichen getrennten Abschnitts (Buchstaben, Ziffern oder Satzzeichen) steht das Zeichen {symbol} genau {d}-mal"
            ),
            (Style::Fixed, _) => format!(
                "between every two consecutive characters of a whitespace-separated token (letters, digits, or punctuation) stands the symbol {symbol} repeated {d} time(s)"
            ),
            (Style::Alternating, "ar") => format!(
                "بين كل رمزين متتاليين داخل المقطع المفصول بمسافة (حروف أو أرقام أو علامات ترقيم) توجد {d} رموز ضوضاء تدور بالترتيب في الأبجدية {} ثم تعود من البداية",
                self.symbols.iter().collect::<String>()
            ),
            (Style::Alternating, "de") => format!(
                "zwischen je zwei Zeichen eines durch Leerzeichen getrennten Abschnitts (Buchstaben, Ziffern oder Satzzeichen) stehen {d} Rauschzeichen, die der Reihe nach durch das Alphabet {} rotieren",
                self.symbols.iter().collect::<String>()
            ),
            (Style::Alternating, _) => format!(
                "between every two consecutive characters of a whitespace-separated token (letters, digits, or punctuation) stand {d} noise symbols cycling in order through the alphabet {}",
                self.symbols.iter().collect::<String>()
            ),
            (Style::Runs, "ar") => format!(
                "بين الرموز داخل المقطع المفصول بمسافة (حروف أو أرقام أو علامات ترقيم) يوجد الرمز {symbol} بعدد يتغير حسب موضع الفجوة: {d} ثم {} ثم {} ثم يتكرر",
                d + 1,
                d + 2
            ),
            (Style::Runs, "de") => format!(
                "zwischen den Zeichen eines durch Leerzeichen getrennten Abschnitts (Buchstaben, Ziffern oder Satzzeichen) steht das Zeichen {symbol} in wechselnder Anzahl: {d}, dann {}, dann {}, dann wieder von vorn",
                d + 1,
                d + 2
            ),
            (Style::Runs, _) => format!(
                "between the characters of a whitespace-separated token (letters, digits, or punctuation) stands the symbol {symbol} in a run whose length cycles {d}, {}, {} by gap position",
                d + 1,
                d + 2
            ),
            (Style::Mirrored, "ar") => format!(
                "بين الرموز داخل المقطع المفصول بمسافة (حروف أو أرقام أو علامات ترقيم) يوجد الرمز {symbol} بعدد يتبع النمط المنعكس {d}، {}، {}، {} ويتكرر",
                d + 1,
                d + 2,
                d + 1
            ),
            (Style::Mirrored, "de") => format!(
                "zwischen den Zeichen eines durch Leerzeichen getrennten Abschnitts (Buchstaben, Ziffern oder Satzzeichen) steht das Zeichen {symbol} in gespiegelter Anzahl {d}, {}, {}, {}, dann wieder von vorn",
                d + 1,
                d + 2,
                d + 1
            ),
            (Style::Mirrored, _) => format!(
                "between the characters of a whitespace-separated token (letters, digits, or punctuation) stands the symbol {symbol} in a mirrored run-length pattern {d}, {}, {}, {} repeating",
                d + 1,
                d + 2,
                d + 1
            ),
            (Style::Permutation, "ar") => format!(
                "الحروف والأرقام مستبدلة بالتبديل التالي (الأصلي ثم المشفر): {}، وبين كل رمزين متتاليين داخل المقطع المفصول بمسافة (حروف أو أرقام أو علامات ترقيم) يوجد الرمز {symbol} مكررًا {d} مرة",
                self.permutation_text()
            ),
            (Style::Permutation, "de") => format!(
                "Buchstaben und Ziffern sind durch diese Vertauschung ersetzt (Original dann verschlüsselt): {}; zwischen je zwei Zeichen eines durch Leerzeichen getrennten Abschnitts (Buchstaben, Ziffern oder Satzzeichen) steht das Zeichen {symbol} genau {d}-mal",
                self.permutation_text()
            ),
            (Style::Permutation, _) => format!(
                "letters and digits are substituted by this permutation (plain then encoded): {}; between every two consecutive characters of a whitespace-separated token (letters, digits, or punctuation) stands the symbol {symbol} repeated {d} time(s)",
                self.permutation_text()
            ),
        };
        let restart = match language {
            "ar" => "; تُعدّ الفجوات عبر النص كله من أول فجوة، وتبدأ من جديد عند ترميز الإجابة",
            "de" => "; Lücken werden über den ganzen Text ab der ersten Lücke gezählt und beginnen bei der Antwort erneut",
            _ => "; gaps are counted across the whole text from the first gap and restart from the beginning when encoding the answer",
        };
        format!("{base}{restart}")
    }

    fn permutation_text(&self) -> String {
        self.permutation
            .iter()
            .map(|(plain, encoded)| format!("{plain}>{encoded}"))
            .collect::<Vec<_>>()
            .join(" ")
    }
}

/// Generate the plain question and its known answer for a seed.
fn plain_question(seed: u64, options: &NoiseOptions) -> (String, String) {
    if let (Some(question), Some(answer)) = (&options.question, &options.answer) {
        return (question.clone(), answer.clone());
    }
    let mut rng = PyRandom::new(seed ^ 0x5155_4553_5449_4F4E);
    match options.kind.as_str() {
        "reverse" => {
            let bank: &[&str] = match options.language.as_str() {
                "ar" => &WORDS_AR,
                "de" => &WORDS_DE,
                _ => &WORDS_EN,
            };
            let word = bank[rng.choice_index(bank.len())];
            let answer: String = word.chars().rev().collect();
            let question = match options.language.as_str() {
                "ar" => format!("اعكس كلمة {word}"),
                "de" => format!("Kehre das Wort {word} um"),
                _ => format!("Reverse the word {word}"),
            };
            (question, answer)
        }
        _ => {
            // arithmetic
            let op = ["+", "-", "*"][rng.choice_index(3)];
            let (a, b) = if op == "*" {
                (rng.randint(6, 19), rng.randint(3, 9))
            } else {
                (rng.randint(12, 98), rng.randint(11, 89))
            };
            let value = match op {
                "+" => a + b,
                "-" => a - b,
                _ => a * b,
            };
            let question = match options.language.as_str() {
                "ar" => format!("ما ناتج {a} {op} {b}؟"),
                "de" => format!("Was ist {a} {op} {b}?"),
                _ => format!("What is {a} {op} {b}?"),
            };
            (question, value.to_string())
        }
    }
}

/// Reject content that would be visually ambiguous or
/// unencodable under this pattern. Loud, never silent.
fn validate_content(pattern: &NoisePattern, question: &str, answer: &str) -> Result<(), String> {
    if question.trim().is_empty() || answer.trim().is_empty() {
        return Err("noise-channel question and answer must be non-empty".into());
    }
    let symbols = pattern.symbols_in_use();
    for (label, text) in [("question", question), ("answer", answer)] {
        for c in text.chars() {
            if symbols.contains(&c) {
                return Err(format!(
                    "{label} contains noise symbol {c:?} in use by this pattern; choose another seed or style so decoding stays unambiguous"
                ));
            }
        }
    }
    // Encoding must succeed for both texts (permutation alphabet).
    pattern.encode(question)?;
    pattern.encode(answer)?;
    Ok(())
}

/// Character-level similarity in [0, 1]: 1 - edit distance over
/// the longer length. Exact strings score 1.
///
/// Oversized inputs (audit 2026-12-20): the exact DP is
/// quadratic when both sides are huge — a 20k-char malformed
/// answer against its own re-encoding took ~16s in debug.
/// Above a work bound this returns a linear-time lower bound
/// instead: a greedily matched common subsequence of length L
/// proves edit distance <= max_len - L, so L / max_len never
/// exceeds the exact similarity (tightening only), is 1 iff
/// the strings are equal, and is exact whenever one side is a
/// subsequence of the other. Normal-sized inputs are unchanged.
pub(crate) fn similarity(a: &str, b: &str) -> f64 {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    if a.is_empty() && b.is_empty() {
        return 1.0;
    }
    if a.len().saturating_mul(b.len()) > 4_000_000 {
        let mut matched = 0usize;
        let mut j = 0usize;
        for c in &a {
            while j < b.len() && b[j] != *c {
                j += 1;
            }
            if j == b.len() {
                break;
            }
            matched += 1;
            j += 1;
        }
        return matched as f64 / a.len().max(b.len()) as f64;
    }
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    let mut curr = vec![0usize; b.len() + 1];
    for i in 1..=a.len() {
        curr[0] = i;
        for j in 1..=b.len() {
            let substitution = prev[j - 1] + usize::from(a[i - 1] != b[j - 1]);
            curr[j] = substitution.min(prev[j] + 1).min(curr[j - 1] + 1);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    let distance = prev[b.len()] as f64;
    1.0 - distance / a.len().max(b.len()) as f64
}

/// The noisy-channel extension: first extension on the contract.
pub struct NoiseChannel;

impl TaskExtension for NoiseChannel {
    fn name(&self) -> &str {
        "noise-channel"
    }

    fn description(&self) -> &str {
        "obfuscated question, answer re-encoded in the same noise pattern: linguistic understanding + generative encoding"
    }

    fn uniqueness_obligation(&self) -> &str {
        "encoding is injective with positional decoding decode(encode(x))=x for every style (lean/NoiseChannel.lean), and the plain answer is known by construction, so exactly one encoded answer — the ideal — can score verdict 1"
    }

    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        let options = NoiseOptions::parse(params)?;
        let pattern = NoisePattern::derive(seed, options.style, options.density);
        let (question, answer) = plain_question(seed, &options);
        validate_content(&pattern, &question, &answer)?;
        let encoded_question = pattern.encode(&question)?;
        let ideal = pattern.encode(&answer)?;
        // Witness check, by construction: the ideal decodes back
        // to the known answer, and re-encoding is exact.
        let (decoded, well_formed) = pattern.decode(&ideal);
        if !well_formed || decoded != answer.split_whitespace().collect::<Vec<_>>().join(" ") {
            return Err("internal error: ideal does not decode to the known answer".into());
        }
        let rule = pattern.rule_text(&options.language);
        let prompt = match options.language.as_str() {
            "ar" => format!(
                "السؤال التالي مشوش برموز بين رموز كل مقطع مفصول بمسافة، بما فيها الأرقام وعلامات الترقيم. القاعدة: {rule}. المسافات بين الكلمات كما هي. فك تشويش السؤال، وأجب عنه، ثم اكتب إجابتك مشوشة بنفس القاعدة بالضبط. اكتب الإجابة المشوشة فقط، بلا أي شرح.\n{encoded_question}"
            ),
            "de" => format!(
                "Die folgende Frage ist mit Zeichen zwischen allen Zeichen jedes durch Leerzeichen getrennten Abschnitts verrauscht, einschließlich Ziffern und Satzzeichen. Regel: {rule}. Leerzeichen zwischen Wörtern bleiben. Entschlüssele die Frage, beantworte sie und schreibe deine Antwort mit genau derselben Regel verrauscht. Schreibe nur die verrauschte Antwort, ohne Erklärung.\n{encoded_question}"
            ),
            _ => format!(
                "The following question is obfuscated with symbols between every character of each whitespace-separated token, including digits and punctuation. Rule: {rule}. Spaces between words are unchanged. Decode the question, answer it, then write your answer obfuscated by exactly the same rule. Write only the obfuscated answer, with no explanation.\n{encoded_question}"
            ),
        };
        Ok(ExtensionTask {
            extension: self.name().to_string(),
            seed,
            params: params.clone(),
            prompt,
            ideal,
            unique: true,
            metadata: vec![
                ("style".into(), options.style.name().into()),
                ("density".into(), options.density.to_string()),
                ("language".into(), options.language.clone()),
                ("kind".into(), options.kind.clone()),
                ("plain_question".into(), question),
                ("plain_answer".into(), answer),
                ("encoded_question".into(), encoded_question),
            ],
        })
    }

    /// Specialized certificate: re-derive pattern and plain
    /// question/answer from seed+params, bind every metadata
    /// field, and check encode/decode injectivity on this task.
    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        if !task.unique || task.extension != self.name() {
            return Ok(false);
        }
        let options = NoiseOptions::parse(&task.params)?;
        let pattern = NoisePattern::derive(task.seed, options.style, options.density);
        let (question, answer) = plain_question(task.seed, &options);
        validate_content(&pattern, &question, &answer)?;
        let encoded_question = pattern.encode(&question)?;
        let ideal = pattern.encode(&answer)?;
        let (decoded, well_formed) = pattern.decode(&ideal);
        let normalized = answer.split_whitespace().collect::<Vec<_>>().join(" ");
        Ok(well_formed
            && decoded == normalized
            && task.ideal == ideal
            && task.meta("style") == Some(options.style.name())
            && task.meta("density") == Some(options.density.to_string().as_str())
            && task.meta("language") == Some(options.language.as_str())
            && task.meta("kind") == Some(options.kind.as_str())
            && task.meta("plain_question") == Some(question.as_str())
            && task.meta("plain_answer") == Some(answer.as_str())
            && task.meta("encoded_question") == Some(encoded_question.as_str())
            && task.prompt.contains(&pattern.rule_text(&options.language))
            && task.prompt.ends_with(&encoded_question))
    }

    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        let options = NoiseOptions::parse(&task.params)?;
        let pattern = NoisePattern::derive(task.seed, options.style, options.density);
        let plain_answer = task
            .meta("plain_answer")
            .ok_or("noise-channel task is missing plain_answer metadata")?
            .to_string();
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
        // noise symbol, so extra separator ink glued to either
        // end of a token (never emitted by any encoding) used
        // to keep content at 1.0. The stripped candidate only
        // counts when no noise symbol sits at a token boundary;
        // internal wrong-density separators still count.
        let symbols = pattern.symbols_in_use();
        let boundary_ink = submitted.split_whitespace().any(|token| {
            token.chars().next().is_some_and(|c| symbols.contains(&c))
                || token.chars().last().is_some_and(|c| symbols.contains(&c))
        });
        // Content: best decode candidate against the known answer.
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
        // Form: submitted against the correct encoding of what
        // was positionally decoded. Empty answers, decoded
        // content carrying noise symbols (extra separator ink
        // re-read as content), and whitespace padding around an
        // otherwise exact encoding never read as perfect form.
        let re_encoded = pattern.encode(&decoded_positional).unwrap_or_default();
        let decoded_clean = !decoded_positional.is_empty()
            && !decoded_positional.chars().any(|c| symbols.contains(&c));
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
    fn roundtrip_every_style_density_language() {
        for style in ["fixed", "alternating", "runs", "mirrored", "permutation"] {
            for density in ["1", "2", "3", "4"] {
                for language in ["en", "de"] {
                    let task = NoiseChannel
                        .generate(
                            42,
                            &params(&[
                                ("style", style),
                                ("density", density),
                                ("language", language),
                            ]),
                        )
                        .unwrap();
                    assert!(task.unique);
                    let score = NoiseChannel.score(&task, &task.ideal).unwrap();
                    assert_eq!(score.verdict, 1.0, "{style}/{density}/{language}");
                    assert_eq!(score.classification, "exact");
                }
            }
        }
        // Arabic with every non-permutation style.
        for style in ["fixed", "alternating", "runs", "mirrored"] {
            let task = NoiseChannel
                .generate(
                    7,
                    &params(&[("style", style), ("language", "ar"), ("kind", "reverse")]),
                )
                .unwrap();
            assert_eq!(
                NoiseChannel.score(&task, &task.ideal).unwrap().verdict,
                1.0,
                "{style}/ar"
            );
        }
    }

    #[test]
    fn encode_decode_roundtrip_direct() {
        for style in [
            Style::Fixed,
            Style::Alternating,
            Style::Runs,
            Style::Mirrored,
            Style::Permutation,
        ] {
            let pattern = NoisePattern::derive(99, style, 3);
            for text in ["105", "hello world", "a", "ab cd ef"] {
                let encoded = pattern.encode(text).unwrap();
                let (decoded, well_formed) = pattern.decode(&encoded);
                assert!(well_formed, "{style:?} {text:?} -> {encoded:?}");
                assert_eq!(decoded, text, "{style:?}");
            }
        }
    }

    #[test]
    fn scoring_classifications() {
        let task = NoiseChannel
            .generate(42, &params(&[("style", "fixed"), ("density", "2")]))
            .unwrap();
        assert!(task
            .prompt
            .contains("characters of a whitespace-separated token"));
        assert!(task.prompt.contains("including digits and punctuation"));
        assert!(task
            .prompt
            .contains("restart from the beginning when encoding the answer"));
        assert!(!task.prompt.contains("consecutive letters"));
        let plain = task.meta("plain_answer").unwrap().to_string();
        // Right answer, sent plain: wrong encoding.
        let score = NoiseChannel.score(&task, &plain).unwrap();
        assert_eq!(score.verdict, 0.0);
        assert_eq!(score.classification, "right_answer_wrong_encoding");
        assert_eq!(score.content_score, 1.0);
        // Wrong answer, correctly encoded.
        let options = NoiseOptions::parse(&task.params).unwrap();
        let pattern = NoisePattern::derive(task.seed, options.style, options.density);
        let wrong_encoded = pattern.encode("999999").unwrap();
        let score = NoiseChannel.score(&task, &wrong_encoded).unwrap();
        assert_eq!(score.classification, "wrong_answer_right_encoding");
        assert_eq!(score.form_score, 1.0);
        assert!(score.content_score < 1.0);
        // Gibberish: both wrong; empty: undecodable.
        assert_eq!(
            NoiseChannel.score(&task, "zzz").unwrap().classification,
            "both_wrong"
        );
        assert_eq!(
            NoiseChannel.score(&task, "  ").unwrap().classification,
            "undecodable"
        );
    }

    #[test]
    fn custom_question_and_rejections() {
        let task = NoiseChannel
            .generate(
                5,
                &params(&[
                    ("question", "What is the capital of France?"),
                    ("answer", "Paris"),
                    ("style", "mirrored"),
                ]),
            )
            .unwrap();
        assert_eq!(task.meta("kind"), Some("custom"));
        assert_eq!(NoiseChannel.score(&task, &task.ideal).unwrap().verdict, 1.0);
        // Unknown keys, bad density, half a custom pair: loud.
        assert!(NoiseChannel
            .generate(5, &params(&[("bogus", "x")]))
            .is_err());
        assert!(NoiseChannel
            .generate(5, &params(&[("density", "9")]))
            .is_err());
        assert!(NoiseChannel
            .generate(5, &params(&[("question", "Why?")]))
            .is_err());
        // Permutation cannot encode Arabic letters.
        assert!(NoiseChannel
            .generate(
                5,
                &params(&[
                    ("style", "permutation"),
                    ("language", "ar"),
                    ("kind", "reverse")
                ])
            )
            .is_err());
    }

    #[test]
    fn registry_validation_and_battery_distinct() {
        let registry = Registry::with_builtins();
        let report = registry.validate("noise-channel", 1000, 8).unwrap();
        assert!(report.valid, "{:?}", report.violations);
        // BLUE A (2026-12-28): default arithmetic issuance is
        // refused by the template-decode-solve gate; the
        // distinct-battery contract is exercised on a custom
        // question outside the template.
        assert!(registry
            .generate_battery("noise-channel", 2000, 12, &params(&[("style", "runs")]), 64)
            .is_err());
        // Alternating, not runs: with a fixed custom question
        // a runs prompt varies only by its single symbol (12
        // possibilities), so probe seeds collide on identical
        // prompt+ideal and battery validation rightly refuses.
        // The seed-shuffled alternating alphabet makes each
        // seed's prompt distinct.
        let battery = registry
            .generate_battery(
                "noise-channel",
                2000,
                12,
                &params(&[
                    ("style", "alternating"),
                    ("question", "Which planet is known as the red planet today"),
                    ("answer", "Mars"),
                ]),
                64,
            )
            .unwrap();
        assert_eq!(battery.tasks.len(), 12);
        let mut seen = std::collections::HashSet::new();
        for task in &battery.tasks {
            assert!(seen.insert((task.prompt.clone(), task.ideal.clone())));
            assert!(task.unique);
        }
    }

    #[test]
    fn deterministic_and_seed_sensitive() {
        let a = NoiseChannel.generate(123, &Vec::new()).unwrap();
        let b = NoiseChannel.generate(123, &Vec::new()).unwrap();
        assert_eq!(a.prompt, b.prompt);
        assert_eq!(a.ideal, b.ideal);
        let c = NoiseChannel.generate(124, &Vec::new()).unwrap();
        assert_ne!((a.prompt, a.ideal), (c.prompt, c.ideal));
    }

    fn fingerprint(prompt: &str, ideal: &str) -> String {
        let h = engine_core::fnv1a_of(prompt.bytes().chain([0xff]).chain(ideal.bytes()));
        format!("{h:016x}")
    }

    #[test]
    fn boundary_separator_ink_and_empty_never_read_perfect() {
        // Audit 2026-12-20: trailing separator ink read
        // content+form 1/1, leading separator ink content 1.0,
        // padding 1/1, and the empty answer form 1.0.
        let task = NoiseChannel
            .generate(
                7,
                &params(&[
                    ("question", "Capital of France?"),
                    ("answer", "Paris"),
                    ("style", "fixed"),
                    ("density", "2"),
                ]),
            )
            .unwrap();
        assert_eq!(task.ideal, "P==a==r==i==s");
        assert_eq!(fingerprint(&task.prompt, &task.ideal), "d4baf6682f73477e");
        let seeded = NoiseChannel.generate(7, &Vec::new()).unwrap();
        assert_eq!(
            fingerprint(&seeded.prompt, &seeded.ideal),
            "5fa3e2077b2972fd"
        );
        let exact = NoiseChannel.score(&task, &task.ideal).unwrap();
        assert_eq!(
            (exact.verdict, exact.content_score, exact.form_score),
            (1.0, 1.0, 1.0)
        );
        let pad = NoiseChannel
            .score(&task, &format!("\n{} \n", task.ideal))
            .unwrap();
        assert_eq!(
            (pad.verdict, pad.content_score, pad.form_score),
            (0.0, 1.0, 0.99)
        );
        let empty = NoiseChannel.score(&task, "").unwrap();
        assert_eq!(
            (empty.verdict, empty.content_score, empty.form_score),
            (0.0, 0.0, 0.0)
        );
        let trailing = NoiseChannel
            .score(&task, &format!("{}===", task.ideal))
            .unwrap();
        assert_eq!(trailing.verdict, 0.0);
        assert!(
            (trailing.content_score - (5.0 / 16.0)).abs() < 1e-12,
            "{} vs {}",
            trailing.content_score,
            5.0 / 16.0
        );
        assert!(
            (trailing.form_score - (13.0 / 16.0)).abs() < 1e-12,
            "{} vs {}",
            trailing.form_score,
            13.0 / 16.0
        );
        for answer in [
            format!("=={}", task.ideal),
            "Paris==".to_string(),
            format!("{} ===", task.ideal),
            format!("{}\u{20ac}\u{20ac}\u{20ac}", task.ideal),
        ] {
            let s = NoiseChannel.score(&task, &answer).unwrap();
            assert_eq!(s.verdict, 0.0, "{answer:?}");
            assert!(
                s.content_score < 1.0,
                "{answer:?} content {}",
                s.content_score
            );
            assert!(s.form_score < 1.0, "{answer:?} form {}", s.form_score);
        }
        // Residual by design: a correctly encoded longer text
        // keeps encoding form 1.0 with content below 1, and an
        // internal wrong-density separator keeps content 1.0
        // with form below 1. Neither reads 1/1.
        let dup = NoiseChannel
            .score(&task, &format!("{} {}", task.ideal, task.ideal))
            .unwrap();
        assert_eq!((dup.verdict, dup.form_score), (0.0, 1.0));
        assert!(
            (dup.content_score - (5.0 / 11.0)).abs() < 1e-12,
            "{} vs {}",
            dup.content_score,
            5.0 / 11.0
        );
        let internal = NoiseChannel.score(&task, "P===a==r==i==s").unwrap();
        assert_eq!(internal.content_score, 1.0);
        assert!(internal.form_score < 1.0);
        // Oversized malformed answer: bounded similarity, no
        // quadratic blowup (20k chars took ~16s before).
        let huge = NoiseChannel
            .score(&task, &"\u{20ac}".repeat(20_000))
            .unwrap();
        assert_eq!(
            (huge.verdict, huge.content_score, huge.form_score),
            (0.0, 0.0, 0.0)
        );
        assert_eq!(similarity(&"a".repeat(20_000), &"a".repeat(20_000)), 1.0);
        assert!(similarity(&"ab".repeat(10_000), &"ba".repeat(10_000)) < 1.0);
        // Corrupt metadata/params are loud errors.
        let mut tampered = task.clone();
        tampered.metadata.retain(|(k, _)| k != "plain_answer");
        assert!(NoiseChannel.score(&tampered, &task.ideal).is_err());
        assert!(NoiseChannel
            .generate(1, &params(&[("density", "\u{20ac}")]))
            .is_err());
    }
}
