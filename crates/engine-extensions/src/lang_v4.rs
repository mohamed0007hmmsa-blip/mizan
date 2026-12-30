//! Language-branch v5 redesign (BLUE A2, 2026-12-28),
//! replacing the v4 semantics in this file under the same
//! registered names (`noise-channel-v4`,
//! `mixed-language-v4`, `crosslingual-invariance-v4`,
//! `noise-distort-letter-v4`; the registry in `extension.rs`
//! is outside this round's reservation, so the `-v4` suffix
//! is a legacy identifier, not the design version —
//! coordinator to rename). All four stay diagnostic
//! (`headline=false`): no real-model evidence yet.
//!
//! Why v4 was killed: lexicon/operator lines were
//! positionally regular and each operator definition was one
//! memorised phrase template, so a component-blind slot /
//! phrase-table parser with zero language semantics scored
//! 400/400 on every branch (BLUE A measurement). Expanding
//! phrase lists would fake the class, so v5 is a different
//! root: meaning-dependent composition.
//!
//! v5 design. Every fresh operator definition is a small
//! program stated in natural language, composed per task
//! from: a base rule, an exception rule that replaces the
//! base when a stated condition on the inputs holds
//! (negation/quantifier scope: "except when…", "the usual
//! rule does not apply when…", "if…otherwise…"), a final
//! quantified adjustment ("add q for every one of the two
//! numbers that is even", "shift every vowel…"), an optional
//! negated contrast ("do not compute X; instead, Y"), an
//! optional irrelevant distractor mention, and shuffled
//! clause order. The query is a short discourse whose
//! sentences appear in shuffled order: application order is
//! stated by ordinal words (first/next/finally) or by a
//! relation ("applied immediately after …"), the starting
//! value/word is stated against a negated decoy ("start
//! with A, not with B"), a decoy operation is excluded by
//! an exception sentence ("use every operation named here
//! except D"), and irrelevant mentions are labelled as
//! such. Position therefore does not determine meaning: a
//! positional slot parser picks up decoys and the wrong
//! order, a whole-phrase table has no entry for a fresh
//! composed definition, and a keyword parser that ignores
//! negation/exception/quantifier scope computes the wrong
//! function. Generation enforces, and the certificate
//! re-checks from the prompt only, that the semantic
//! features are active (exception/quantifier effects on at
//! least two of the three composed steps, base-only result
//! differs from the ideal, mention order differs from
//! application order, decoys present, distinct completions
//! when any single composed operator is varied over all 24
//! defined operators).
//!
//! Declared boundary (honest): a parser that composes
//! clause meanings with exception/negation/quantifier scope
//! and discourse order is reading the semantics — that is
//! the honest class these branches measure, not a cheat
//! class defeated here. The defeated classes are named
//! gate baselines: component-blind phrase table,
//! keyword-slot positional, base-only (ignore
//! exception+quantifier), mention-order (ignore ordinals),
//! negation-blind positional, plus the v4 partial-ignore /
//! MAP / copy / constant ablations. Any baseline
//! reproducing the ideal refuses issuance.
//!
//! Single source: each family builds one spec; prompt body,
//! ideal and certificate derive from it. Bodies state every
//! rule the scorer enforces (order, negation, exception,
//! final adjustment, encoding); the registry fairness block
//! is the only answer-format statement. Exactly one
//! verdict-1 string modulo the declared line-whitespace
//! equivalence. Measurement seeds must be secret/fresh.

use crate::extension::{
    reject_unknown_params, ExtensionParams, ExtensionScore, ExtensionTask, TaskExtension,
};
use engine_core::pyrng::PyRandom;
use std::collections::{BTreeMap, HashSet};

/// Lexicon entries per task (values / translation pairs).
pub const LEX_N: usize = 24;
/// Fresh composed operator definitions per task.
pub const OP_N: usize = 24;
/// Composed operators in the query (distinct).
pub const N_OPS: usize = 3;
/// Fixed nonce-word length (kills the length channel).
pub const NONCE_LEN: usize = 6;

const CONS: &[u8] = b"bcdfghjklmnpqrstvwxz";
const VOW: &[u8] = b"aeiou";
/// Language index: 0 = English, 1 = Arabic, 2 = German.
const LANGS: [&str; 3] = ["en", "ar", "de"];

fn rng_for(seed: u64, salt: u64) -> PyRandom {
    PyRandom::new(seed ^ salt)
}

fn pick<'a, T>(rng: &mut PyRandom, items: &'a [T]) -> &'a T {
    &items[rng.choice_index(items.len())]
}

fn nonce(rng: &mut PyRandom, used: &mut HashSet<String>) -> String {
    loop {
        let cs = rng.sample_indices(CONS.len(), 3);
        let vs = rng.sample_indices(VOW.len(), 3);
        let w: String = [
            CONS[cs[0]],
            VOW[vs[0]],
            CONS[cs[1]],
            VOW[vs[1]],
            CONS[cs[2]],
            VOW[vs[2]],
        ]
        .iter()
        .map(|b| *b as char)
        .collect();
        if used.insert(w.clone()) {
            return w;
        }
    }
}

fn capitalize(s: &str) -> String {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) => c.to_uppercase().collect::<String>() + chars.as_str(),
        None => String::new(),
    }
}

fn phrase_numbers(s: &str) -> Vec<i64> {
    let mut nums = Vec::new();
    let mut cur = String::new();
    for c in s.chars().chain([' ']) {
        if c.is_ascii_digit() {
            cur.push(c);
        } else if !cur.is_empty() {
            nums.push(cur.parse().unwrap_or(0));
            cur.clear();
        }
    }
    nums
}

fn normalize_digits(s: &str) -> String {
    let mut out = String::new();
    let mut in_digits = false;
    for c in s.chars() {
        if c.is_ascii_digit() {
            if !in_digits {
                out.push('#');
            }
            in_digits = true;
        } else {
            out.push(c);
            in_digits = false;
        }
    }
    out
}

/// Split a definition/query text into sentences (each
/// generated sentence ends with '.'; no abbreviations).
fn sentences(text: &str) -> Vec<String> {
    text.split(". ")
        .map(|s| s.trim().trim_end_matches('.').trim().to_string())
        .filter(|s| !s.is_empty())
        .collect()
}

// ================= arithmetic operator programs =================
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Affine {
    a: i64,
    b: i64,
    k: i64,
}

impl Affine {
    fn apply(self, x: i64, y: i64) -> i64 {
        self.a * x + self.b * y + self.k
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Cond {
    XGt(i64),
    XLt(i64),
    YGt(i64),
    YLt(i64),
    XEven,
    XOdd,
    YEven,
    YOdd,
    SumGt(i64),
    XGty,
    XLty,
}

impl Cond {
    fn holds(self, x: i64, y: i64) -> bool {
        match self {
            Cond::XGt(t) => x > t,
            Cond::XLt(t) => x < t,
            Cond::YGt(t) => y > t,
            Cond::YLt(t) => y < t,
            Cond::XEven => x % 2 == 0,
            Cond::XOdd => x % 2 != 0,
            Cond::YEven => y % 2 == 0,
            Cond::YOdd => y % 2 != 0,
            Cond::SumGt(t) => x + y > t,
            Cond::XGty => x > y,
            Cond::XLty => x < y,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum QuantProp {
    Even,
    Odd,
    Gt(i64),
    Mult3,
}

impl QuantProp {
    fn count(self, x: i64, y: i64) -> i64 {
        [x, y]
            .iter()
            .filter(|v| match self {
                QuantProp::Even => *v % 2 == 0,
                QuantProp::Odd => *v % 2 != 0,
                QuantProp::Gt(t) => **v > t,
                QuantProp::Mult3 => *v % 3 == 0,
            })
            .count() as i64
    }
}

/// One fresh operator: base rule, exception rule replacing
/// it when `cond` holds, then a quantified final adjustment
/// `sign * q * count(prop)` over the two input numbers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct ArithOp5 {
    base: Affine,
    cond: Cond,
    alt: Affine,
    quant_sign: i64,
    quant_q: i64,
    quant_prop: QuantProp,
}

impl ArithOp5 {
    fn apply(self, x: i64, y: i64) -> i64 {
        let r = if self.cond.holds(x, y) {
            self.alt.apply(x, y)
        } else {
            self.base.apply(x, y)
        };
        r + self.quant_sign * self.quant_q * self.quant_prop.count(x, y)
    }
    /// Effect of the semantic features at (x, y): exception
    /// triggered with a different result, or quantified
    /// adjustment nonzero.
    fn feature_active(self, x: i64, y: i64) -> bool {
        (self.cond.holds(x, y) && self.alt.apply(x, y) != self.base.apply(x, y))
            || self.quant_prop.count(x, y) != 0
    }
    fn signature(self) -> Vec<i64> {
        let mut sig = Vec::new();
        for x in [12i64, 25, 40, 61, 100, 250] {
            for y in [12i64, 17, 30, 45, 61] {
                sig.push(self.apply(x, y));
            }
        }
        sig
    }
}

fn sample_affine(rng: &mut PyRandom) -> Affine {
    let a = rng.randint(1, 3);
    let b = *pick(rng, &[-1i64, 1, 2, 3]);
    let k = if b == -1 {
        rng.randint(70, 97)
    } else {
        rng.randint(2, 29)
    };
    Affine { a, b, k }
}

fn sample_cond(rng: &mut PyRandom) -> Cond {
    match rng.choice_index(11) {
        0 => Cond::XGt(*pick(rng, &[40i64, 80, 120, 200, 350])),
        1 => Cond::XLt(*pick(rng, &[30i64, 60, 100, 180])),
        2 => Cond::YGt(*pick(rng, &[25i64, 35, 45, 55])),
        3 => Cond::YLt(*pick(rng, &[25i64, 35, 45, 55])),
        4 => Cond::XEven,
        5 => Cond::XOdd,
        6 => Cond::YEven,
        7 => Cond::YOdd,
        8 => Cond::SumGt(*pick(rng, &[80i64, 140, 220, 350])),
        9 => Cond::XGty,
        _ => Cond::XLty,
    }
}

fn sample_arith_op(rng: &mut PyRandom) -> ArithOp5 {
    let base = sample_affine(rng);
    let mut alt = sample_affine(rng);
    while alt == base {
        alt = sample_affine(rng);
    }
    let quant_prop = match rng.choice_index(4) {
        0 => QuantProp::Even,
        1 => QuantProp::Odd,
        2 => QuantProp::Gt(*pick(rng, &[30i64, 45, 60])),
        _ => QuantProp::Mult3,
    };
    ArithOp5 {
        base,
        cond: sample_cond(rng),
        alt,
        quant_sign: if rng.choice_index(2) == 0 { 1 } else { -1 },
        quant_q: rng.randint(2, 9),
        quant_prop,
    }
}

// ---------- arithmetic definition surface (en/ar/de) ----------
fn coeff_phrase(lang: usize, first: bool, coeff: i64, coref: bool) -> String {
    match (lang, first, coeff) {
        (0, true, 2) if coref => "the first number added to itself".into(),
        (0, true, 2) => "double the first number".into(),
        (0, true, 3) => "triple the first number".into(),
        (0, true, _) => "the first number".into(),
        (0, false, 2) if coref => "the second number added to itself".into(),
        (0, false, 2) => "double the second number".into(),
        (0, false, 3) => "triple the second number".into(),
        (0, false, _) => "the second number".into(),
        (1, true, 2) if coref => "العدد الأول مضافاً إلى نفسه".into(),
        (1, true, 2) => "ضعف العدد الأول".into(),
        (1, true, 3) => "ثلاثة أمثال العدد الأول".into(),
        (1, true, _) => "العدد الأول".into(),
        (1, false, 2) if coref => "العدد الثاني مضافاً إلى نفسه".into(),
        (1, false, 2) => "ضعف العدد الثاني".into(),
        (1, false, 3) => "ثلاثة أمثال العدد الثاني".into(),
        (1, false, _) => "العدد الثاني".into(),
        (2, true, 2) if coref => "die erste Zahl, zu sich selbst addiert".into(),
        (2, true, 2) => "das Doppelte der ersten Zahl".into(),
        (2, true, 3) => "das Dreifache der ersten Zahl".into(),
        (2, true, _) => "die erste Zahl".into(),
        (2, false, 2) if coref => "die zweite Zahl, zu sich selbst addiert".into(),
        (2, false, 2) => "das Doppelte der zweiten Zahl".into(),
        (2, false, 3) => "das Dreifache der zweiten Zahl".into(),
        _ => "die zweite Zahl".into(),
    }
}

fn affine_phrase(lang: usize, aff: Affine, variant: usize, coref: bool) -> String {
    let a = coeff_phrase(lang, true, aff.a, coref && aff.a == 2);
    let b = coeff_phrase(lang, false, aff.b, coref && aff.b == 2);
    let k = aff.k;
    match (lang, variant % 3, aff.b == -1) {
        (0, 0, false) => format!("{a} plus {b}, then add {k}"),
        (0, 0, true) => format!("{a} minus {b}, then add {k}"),
        (0, 1, false) => format!("add {b} to {a}, then add {k}"),
        (0, 1, true) => format!("subtract {b} from {a}, then add {k}"),
        (0, _, false) => format!("take {a} and add {b} to it, then add {k}"),
        (0, _, true) => format!("take {a} and subtract {b} from it, then add {k}"),
        (1, 0, false) => format!("{a} زائد {b} ثم أضف {k}"),
        (1, 0, true) => format!("{a} ناقص {b} ثم أضف {k}"),
        (1, 1, false) => format!("أضف {b} إلى {a} ثم أضف {k}"),
        (1, 1, true) => format!("اطرح {b} من {a} ثم أضف {k}"),
        (1, _, false) => format!("خذ {a} وأضف {b} إليه ثم أضف {k}"),
        (1, _, true) => format!("خذ {a} واطرح {b} منه ثم أضف {k}"),
        (2, 1, false) => format!("nimm {a}, addiere {b} dazu und addiere dann {k}"),
        (2, 1, true) => format!("nimm {a}, subtrahiere {b} davon und addiere dann {k}"),
        (_, _, false) => format!("{a} plus {b}, dann addiere {k}"),
        (_, _, true) => format!("{a} minus {b}, dann addiere {k}"),
    }
}

fn cond_phrase(lang: usize, cond: Cond) -> String {
    match (lang, cond) {
        (0, Cond::XGt(t)) => format!("the first number is greater than {t}"),
        (0, Cond::XLt(t)) => format!("the first number is smaller than {t}"),
        (0, Cond::YGt(t)) => format!("the second number is greater than {t}"),
        (0, Cond::YLt(t)) => format!("the second number is smaller than {t}"),
        (0, Cond::XEven) => "the first number is even".into(),
        (0, Cond::XOdd) => "the first number is odd".into(),
        (0, Cond::YEven) => "the second number is even".into(),
        (0, Cond::YOdd) => "the second number is odd".into(),
        (0, Cond::SumGt(t)) => format!("the sum of the two numbers is greater than {t}"),
        (0, Cond::XGty) => "the first number is greater than the second number".into(),
        (0, Cond::XLty) => "the first number is smaller than the second number".into(),
        (1, Cond::XGt(t)) => format!("العدد الأول أكبر من {t}"),
        (1, Cond::XLt(t)) => format!("العدد الأول أصغر من {t}"),
        (1, Cond::YGt(t)) => format!("العدد الثاني أكبر من {t}"),
        (1, Cond::YLt(t)) => format!("العدد الثاني أصغر من {t}"),
        (1, Cond::XEven) => "العدد الأول زوجياً".into(),
        (1, Cond::XOdd) => "العدد الأول فردياً".into(),
        (1, Cond::YEven) => "العدد الثاني زوجياً".into(),
        (1, Cond::YOdd) => "العدد الثاني فردياً".into(),
        (1, Cond::SumGt(t)) => format!("مجموع العددين أكبر من {t}"),
        (1, Cond::XGty) => "العدد الأول أكبر من العدد الثاني".into(),
        (1, Cond::XLty) => "العدد الأول أصغر من العدد الثاني".into(),
        (2, Cond::XGt(t)) => format!("die erste Zahl größer als {t} ist"),
        (2, Cond::XLt(t)) => format!("die erste Zahl kleiner als {t} ist"),
        (2, Cond::YGt(t)) => format!("die zweite Zahl größer als {t} ist"),
        (2, Cond::YLt(t)) => format!("die zweite Zahl kleiner als {t} ist"),
        (2, Cond::XEven) => "die erste Zahl gerade ist".into(),
        (2, Cond::XOdd) => "die erste Zahl ungerade ist".into(),
        (2, Cond::YEven) => "die zweite Zahl gerade ist".into(),
        (2, Cond::YOdd) => "die zweite Zahl ungerade ist".into(),
        (2, Cond::SumGt(t)) => format!("die Summe der beiden Zahlen größer als {t} ist"),
        (2, Cond::XGty) => "die erste Zahl größer als die zweite Zahl ist".into(),
        (2, Cond::XLty) => "die erste Zahl kleiner als die zweite Zahl ist".into(),
        (_, cond) => cond_phrase(0, cond),
    }
}

fn quant_phrase(lang: usize, op: ArithOp5) -> String {
    let q = op.quant_q;
    let prop = match (lang, op.quant_prop) {
        (0, QuantProp::Even) => "is even".to_string(),
        (0, QuantProp::Odd) => "is odd".to_string(),
        (0, QuantProp::Gt(t)) => format!("is greater than {t}"),
        (0, QuantProp::Mult3) => "is a multiple of three".to_string(),
        (1, QuantProp::Even) => "يكون زوجياً".to_string(),
        (1, QuantProp::Odd) => "يكون فردياً".to_string(),
        (1, QuantProp::Gt(t)) => format!("يكون أكبر من {t}"),
        (1, QuantProp::Mult3) => "يكون من مضاعفات الثلاثة".to_string(),
        (2, QuantProp::Even) => "gerade ist".to_string(),
        (2, QuantProp::Odd) => "ungerade ist".to_string(),
        (2, QuantProp::Gt(t)) => format!("größer als {t} ist"),
        (2, QuantProp::Mult3) => "ein Vielfaches von drei ist".to_string(),
        _ => "is even".to_string(),
    };
    match (lang, op.quant_sign > 0) {
        (0, true) => format!("finally, add {q} for every one of the two numbers that {prop}"),
        (0, false) => format!("finally, subtract {q} for each of the two numbers that {prop}"),
        (1, true) => format!("أخيراً، أضف {q} عن كل عدد من العددين {prop}"),
        (1, false) => format!("أخيراً، اطرح {q} عن كل عدد من العددين {prop}"),
        (2, true) => format!("addiere schließlich {q} für jede der beiden Zahlen, die {prop}"),
        (2, false) => format!("subtrahiere schließlich {q} für jede der beiden Zahlen, die {prop}"),
        _ => format!("finally, add {q} for every one of the two numbers that {prop}"),
    }
}

fn distractor_sentence(lang: usize, rng: &mut PyRandom, other_nonce: &str) -> String {
    let d = rng.randint(3, 99);
    match (lang, rng.choice_index(3)) {
        (0, 0) => format!("the number {d} is mentioned only as a distraction"),
        (0, 1) => format!("ignore the unrelated number {d}"),
        (0, _) => format!("this operation has nothing to do with {other_nonce}"),
        (1, 0) => format!("العدد {d} مذكور للتشتيت فقط"),
        (1, 1) => format!("تجاهل العدد غير المرتبط {d}"),
        (1, _) => format!("هذه العملية لا علاقة لها بـ{other_nonce}"),
        (2, 0) => format!("die Zahl {d} ist nur eine Ablenkung"),
        (2, 1) => format!("ignoriere die nicht zugehörige Zahl {d}"),
        (_, _) => format!("diese Operation hat nichts mit {other_nonce} zu tun"),
    }
}

/// Render one operator definition as shuffled natural
/// sentences. RNG draws are language-independent in count
/// so crosslingual renderings of one seed stay paired.
fn arith_def_text(lang: usize, op: ArithOp5, rng: &mut PyRandom, other_nonce: &str) -> String {
    let exc_style = rng.choice_index(3);
    let base_variant = rng.choice_index(3);
    let alt_variant = rng.choice_index(3);
    let coref = rng.choice_index(2) == 0;
    let negated = rng.choice_index(3) == 0;
    let with_distractor = rng.choice_index(5) < 3;
    let base = affine_phrase(lang, op.base, base_variant, coref);
    let alt = affine_phrase(lang, op.alt, alt_variant, coref);
    let cond = cond_phrase(lang, op.cond);
    let mut sentences: Vec<String> = Vec::new();
    if exc_style == 2 {
        // If/otherwise: base and exception in one sentence.
        sentences.push(match lang {
            0 => format!("if {cond}, {alt}; otherwise, {base}"),
            1 => format!("إذا كان {cond} فاحسب {alt}، وإلا فاحسب {base}"),
            _ => format!("wenn {cond}, {alt}; sonst {base}"),
        });
    } else {
        if negated {
            // Negated contrast: a wrong rule is named and
            // rejected; only the "instead" part is the base.
            let wrong = Affine {
                a: op.base.b.abs().max(1),
                b: if op.base.a == op.base.b.abs() {
                    -1
                } else {
                    op.base.a
                },
                k: if op.base.b == -1 { 71 } else { 13 },
            };
            let wrong = affine_phrase(lang, wrong, 0, false);
            sentences.push(match lang {
                0 => format!("do not compute {wrong}; instead, {base}"),
                1 => format!("لا تحسب {wrong}؛ بل احسب {base}"),
                _ => format!("berechne nicht {wrong}; berechne stattdessen {base}"),
            });
        } else {
            sentences.push(base);
        }
        sentences.push(match (lang, exc_style) {
            (0, 0) => format!("except when {cond}: then {alt} instead of the usual rule"),
            (0, _) => {
                format!("the usual rule does not apply when {cond}; in that case, {alt}")
            }
            (1, 0) => format!("استثناءً: عندما يكون {cond}، احسب {alt} بدلاً من القاعدة المعتادة"),
            (1, _) => {
                format!("القاعدة المعتادة لا تنطبق عندما يكون {cond}؛ وفي هذه الحالة احسب {alt}")
            }
            (2, 0) => format!("außer wenn {cond}: dann {alt} statt der üblichen Regel"),
            (_, _) => {
                format!("die übliche Regel gilt nicht, wenn {cond}; in diesem Fall {alt}")
            }
        });
    }
    sentences.push(quant_phrase(lang, op));
    if with_distractor {
        sentences.push(distractor_sentence(lang, rng, other_nonce));
    } else {
        // Keep RNG draw count language/style independent.
        let _ = rng.randint(3, 99);
        let _ = rng.choice_index(3);
    }
    rng.shuffle(&mut sentences);
    sentences
        .iter()
        .map(|s| format!("{}.", capitalize(s)))
        .collect::<Vec<_>>()
        .join(" ")
}

// ---------- arithmetic definition parsing (prompt only) ----------
fn strip_negated(text: &str) -> &str {
    for marker in ["instead, ", "بل احسب ", "stattdessen "] {
        if let Some(pos) = text.rfind(marker) {
            return &text[pos + marker.len()..];
        }
    }
    text
}

fn parse_affine(text: &str) -> Option<Affine> {
    let text = strip_negated(text);
    let lower = text.to_lowercase();
    let nums = phrase_numbers(text);
    let k = *nums.last()?;
    let a = if lower.contains("triple the first")
        || lower.contains("ثلاثة أمثال العدد الأول")
        || lower.contains("dreifache der ersten")
    {
        3
    } else if lower.contains("double the first")
        || lower.contains("first number added to itself")
        || lower.contains("ضعف العدد الأول")
        || lower.contains("العدد الأول مضافاً إلى نفسه")
        || lower.contains("doppelte der ersten")
        || lower.contains("erste zahl, zu sich selbst")
    {
        2
    } else if lower.contains("first") || lower.contains("الأول") || lower.contains("erste") {
        1
    } else {
        return None;
    };
    let b = if lower.contains("minus the second")
        || lower.contains("subtract the second")
        || lower.contains("ناقص العدد الثاني")
        || lower.contains("اطرح العدد الثاني")
        || lower.contains("minus die zweite")
        || lower.contains("subtrahiere die zweite")
    {
        -1
    } else if lower.contains("triple the second")
        || lower.contains("ثلاثة أمثال العدد الثاني")
        || lower.contains("dreifache der zweiten")
    {
        3
    } else if lower.contains("double the second")
        || lower.contains("second number added to itself")
        || lower.contains("ضعف العدد الثاني")
        || lower.contains("العدد الثاني مضافاً إلى نفسه")
        || lower.contains("doppelte der zweiten")
        || lower.contains("zweite zahl, zu sich selbst")
    {
        2
    } else if lower.contains("second") || lower.contains("الثاني") || lower.contains("zweite")
    {
        1
    } else {
        return None;
    };
    Some(Affine { a, b, k })
}

fn parse_cond(text: &str) -> Option<Cond> {
    let lower = text.to_lowercase();
    let nums = phrase_numbers(text);
    let t = nums.first().copied();
    if lower.contains("sum of the two")
        || lower.contains("مجموع العددين")
        || lower.contains("summe der beiden")
    {
        return Some(Cond::SumGt(t?));
    }
    if lower.contains("first number is greater than the second")
        || lower.contains("الأول أكبر من العدد الثاني")
        || lower.contains("erste zahl größer als die zweite")
    {
        return Some(Cond::XGty);
    }
    if lower.contains("first number is smaller than the second")
        || lower.contains("الأول أصغر من العدد الثاني")
        || lower.contains("erste zahl kleiner als die zweite")
    {
        return Some(Cond::XLty);
    }
    if lower.contains("first number is greater than")
        || lower.contains("الأول أكبر من")
        || lower.contains("erste zahl größer als")
    {
        return Some(Cond::XGt(t?));
    }
    if lower.contains("first number is smaller than")
        || lower.contains("الأول أصغر من")
        || lower.contains("erste zahl kleiner als")
    {
        return Some(Cond::XLt(t?));
    }
    if lower.contains("second number is greater than")
        || lower.contains("الثاني أكبر من")
        || lower.contains("zweite zahl größer als")
    {
        return Some(Cond::YGt(t?));
    }
    if lower.contains("second number is smaller than")
        || lower.contains("الثاني أصغر من")
        || lower.contains("zweite zahl kleiner als")
    {
        return Some(Cond::YLt(t?));
    }
    if lower.contains("first number is even")
        || lower.contains("الأول زوجياً")
        || lower.contains("erste zahl gerade")
    {
        return Some(Cond::XEven);
    }
    if lower.contains("first number is odd")
        || lower.contains("الأول فردياً")
        || lower.contains("erste zahl ungerade")
    {
        return Some(Cond::XOdd);
    }
    if lower.contains("second number is even")
        || lower.contains("الثاني زوجياً")
        || lower.contains("zweite zahl gerade")
    {
        return Some(Cond::YEven);
    }
    if lower.contains("second number is odd")
        || lower.contains("الثاني فردياً")
        || lower.contains("zweite zahl ungerade")
    {
        return Some(Cond::YOdd);
    }
    None
}

fn parse_quant(text: &str) -> Option<(i64, i64, QuantProp)> {
    let lower = text.to_lowercase();
    let nums = phrase_numbers(text);
    let q = *nums.first()?;
    let sign =
        if lower.contains("subtract") || lower.contains("اطرح") || lower.contains("subtrahiere")
        {
            -1
        } else {
            1
        };
    let prop = if lower.contains("multiple of three")
        || lower.contains("مضاعفات الثلاثة")
        || lower.contains("vielfaches von drei")
    {
        QuantProp::Mult3
    } else if lower.contains("greater than")
        || lower.contains("أكبر من")
        || lower.contains("größer als")
    {
        QuantProp::Gt(*nums.get(1)?)
    } else if lower.contains("odd") || lower.contains("فردياً") || lower.contains("ungerade")
    {
        // Odd before even: German "ungerade" contains "gerade".
        QuantProp::Odd
    } else if lower.contains("even") || lower.contains("زوجياً") || lower.contains("gerade") {
        QuantProp::Even
    } else {
        return None;
    };
    Some((sign, q, prop))
}

fn is_distractor_sentence(lower: &str) -> bool {
    [
        "distraction",
        "unrelated number",
        "nothing to do with",
        "للتشتيت",
        "غير المرتبط",
        "لا علاقة",
        "ablenkung",
        "nicht zugehörige",
        "nichts mit",
    ]
    .iter()
    .any(|m| lower.contains(m))
}

/// Parse one composed operator definition from its text.
fn parse_arith_def(text: &str) -> Option<ArithOp5> {
    let (mut base, mut alt, mut cond, mut quant) = (None, None, None, None);
    for sentence in sentences(text) {
        let lower = sentence.to_lowercase();
        if is_distractor_sentence(&lower) {
            continue;
        }
        if lower.contains("for every")
            || lower.contains("for each")
            || lower.contains("عن كل")
            || lower.contains("für jede")
        {
            quant = parse_quant(&sentence);
            continue;
        }
        // Exception sentences (three styles, three languages).
        let exc: Option<(String, String, Option<String>)> = if let Some((left, base_part)) =
            sentence.split_once("; otherwise, ")
        {
            let (c, a) = left.split_once(", ")?;
            Some((
                c.trim_start_matches("If ")
                    .trim_start_matches("if ")
                    .to_string(),
                a.to_string(),
                Some(base_part.to_string()),
            ))
        } else if let Some((left, base_part)) = sentence.split_once("، وإلا فاحسب ") {
            let (c, a) = left.split_once(" فاحسب ")?;
            Some((
                c.trim_start_matches("إذا كان ").to_string(),
                a.to_string(),
                Some(base_part.to_string()),
            ))
        } else if let Some((left, base_part)) = lower.split_once("; sonst ") {
            let (c, a) = left.split_once(", ")?;
            Some((
                c.trim_start_matches("wenn ").to_string(),
                a.to_string(),
                Some(base_part.to_string()),
            ))
        } else if let Some(rest) = lower.strip_prefix("except when ") {
            let (c, a) = rest.split_once(": then ")?;
            Some((
                c.to_string(),
                a.trim_end_matches(" instead of the usual rule").to_string(),
                None,
            ))
        } else if let Some(rest) = lower.strip_prefix("the usual rule does not apply when ") {
            let (c, a) = rest.split_once("; in that case, ")?;
            Some((c.to_string(), a.to_string(), None))
        } else if let Some(rest) = sentence.strip_prefix("استثناءً: عندما يكون ") {
            let (c, a) = rest.split_once("، احسب ")?;
            Some((
                c.to_string(),
                a.trim_end_matches(" بدلاً من القاعدة المعتادة").to_string(),
                None,
            ))
        } else if let Some(rest) = sentence.strip_prefix("القاعدة المعتادة لا تنطبق عندما يكون ")
        {
            let (c, a) = rest.split_once("؛ وفي هذه الحالة احسب ")?;
            Some((c.to_string(), a.to_string(), None))
        } else if let Some(rest) = lower.strip_prefix("außer wenn ") {
            let (c, a) = rest.split_once(": dann ")?;
            Some((
                c.to_string(),
                a.trim_end_matches(" statt der üblichen regel").to_string(),
                None,
            ))
        } else if let Some(rest) = lower.strip_prefix("die übliche regel gilt nicht, wenn ") {
            let (c, a) = rest.split_once("; in diesem fall ")?;
            Some((c.to_string(), a.to_string(), None))
        } else {
            None
        };
        if let Some((c, a, b)) = exc {
            cond = parse_cond(&c);
            alt = parse_affine(&a);
            if let Some(b) = b {
                base = parse_affine(&b);
            }
            continue;
        }
        base = parse_affine(&sentence);
    }
    Some(ArithOp5 {
        base: base?,
        cond: cond?,
        alt: alt?,
        quant_sign: quant?.0,
        quant_q: quant?.1,
        quant_prop: quant?.2,
    })
}

// ================= word operator programs =================
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct WordOp {
    kind: usize,
    a: i64,
    b: i64,
}

fn apply_word_op(op: WordOp, t: &str) -> String {
    let s: Vec<char> = t.chars().collect();
    let n = s.len();
    let join = |v: &[char]| v.iter().collect::<String>();
    match op.kind {
        0 => join(&s.iter().rev().copied().collect::<Vec<_>>()),
        1 => {
            let k = op.a as usize % n.max(1);
            join(&[&s[k..], &s[..k]].concat())
        }
        2 => {
            let k = op.a as usize % n.max(1);
            join(&[&s[n - k..], &s[..n - k]].concat())
        }
        3 => {
            let mut v = s.clone();
            v.swap((op.a - 1) as usize, (op.b - 1) as usize);
            join(&v)
        }
        4 => {
            let k = op.a as usize;
            let mut v: Vec<char> = s[..k].iter().rev().copied().collect();
            v.extend_from_slice(&s[k..]);
            join(&v)
        }
        5 => {
            let k = op.a as usize;
            let mut v = s[..n - k].to_vec();
            v.extend(s[n - k..].iter().rev());
            join(&v)
        }
        6 => {
            let i = (op.a - 1) as usize;
            let mut v = s.clone();
            let c = v.remove(i);
            v.push(c);
            join(&v)
        }
        7 => {
            let i = (op.a - 1) as usize;
            let mut v = s.clone();
            let c = v.remove(i);
            v.insert(0, c);
            join(&v)
        }
        8 => s
            .iter()
            .map(|c| {
                let x = (*c as i64 - 97 + op.a).rem_euclid(26);
                (97 + x) as u8 as char
            })
            .collect(),
        9 => {
            let r: Vec<char> = s.iter().rev().copied().collect();
            let k = op.a as usize % n.max(1);
            join(&[&r[k..], &r[..k]].concat())
        }
        _ => {
            let mut v = s.clone();
            for i in (0..n.saturating_sub(1)).step_by(2) {
                v.swap(i, i + 1);
            }
            join(&v)
        }
    }
}

const WORD_PHRASE: [[&str; 2]; 11] = [
    ["reverse the word", "write the letters of the word in reverse order"],
    ["move the first {a} letters of the word to its end, keeping their order", "rotate the word left by {a} positions"],
    ["move the last {a} letters of the word to its front, keeping their order", "rotate the word right by {a} positions"],
    ["swap the letters at positions {a} and {b} of the word", "exchange the letter at position {a} with the letter at position {b}"],
    ["reverse the first {a} letters of the word and keep the rest unchanged", "write the first {a} letters backwards and keep the remaining letters as they are"],
    ["reverse the last {a} letters of the word and keep the rest unchanged", "keep the first letters as they are and write the last {a} letters backwards"],
    ["move the letter at position {a} of the word to its end", "take the letter at position {a} and place it after all the other letters"],
    ["move the letter at position {a} of the word to its front", "take the letter at position {a} and place it before all the other letters"],
    ["replace each letter of the word by the letter {a} places later in the alphabet, wrapping from z back to a", "shift every letter of the word forward by {a} places in the alphabet, wrapping from z back to a"],
    ["reverse the word, then move the first {a} letters of the result to its end", "write the word backwards and then rotate the result left by {a} positions"],
    ["swap the first letter with the second, the third with the fourth, and the fifth with the sixth", "exchange each adjacent pair of letters in the word"],
];

fn sample_word_op(rng: &mut PyRandom) -> WordOp {
    let kind = rng.choice_index(WORD_PHRASE.len());
    let (a, b) = match kind {
        1 | 2 | 9 => (rng.randint(1, 5), 0),
        3 => {
            let mut ij = rng.sample_indices(6, 2);
            ij.sort_unstable();
            (ij[0] as i64 + 1, ij[1] as i64 + 1)
        }
        4 | 5 => (rng.randint(2, 5), 0),
        6 => (rng.randint(1, 5), 0),
        7 => (rng.randint(2, 6), 0),
        8 => (rng.randint(1, 25), 0),
        _ => (0, 0),
    };
    WordOp { kind, a, b }
}

fn word_op_phrase(rng: &mut PyRandom, op: WordOp) -> String {
    pick(rng, &WORD_PHRASE[op.kind])
        .replace("{a}", &op.a.to_string())
        .replace("{b}", &op.b.to_string())
}

fn parse_word_phrase(phrase: &str) -> Option<WordOp> {
    let phrase = strip_negated(phrase.trim());
    let lower = phrase.to_lowercase();
    let norm = normalize_digits(&lower);
    let nums = phrase_numbers(&lower);
    for (kind, kind_phrases) in WORD_PHRASE.iter().enumerate() {
        for tmpl in *kind_phrases {
            if normalize_digits(&tmpl.replace("{a}", "#").replace("{b}", "#")) == norm {
                return Some(WordOp {
                    kind,
                    a: nums.first().copied().unwrap_or(0),
                    b: nums.get(1).copied().unwrap_or(0),
                });
            }
        }
    }
    None
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum WCond {
    StartsVowel,
    EndsVowel,
    FirstBeforeM,
    LastAfterM,
    VowelCountGt(i64),
    Contains(char),
}

impl WCond {
    fn holds(self, w: &str) -> bool {
        let chars: Vec<char> = w.chars().collect();
        let is_vowel = |c: char| "aeiou".contains(c);
        match self {
            WCond::StartsVowel => chars.first().map(|c| is_vowel(*c)).unwrap_or(false),
            WCond::EndsVowel => chars.last().map(|c| is_vowel(*c)).unwrap_or(false),
            WCond::FirstBeforeM => chars.first().map(|c| *c < 'm').unwrap_or(false),
            WCond::LastAfterM => chars.last().map(|c| *c > 'm').unwrap_or(false),
            WCond::VowelCountGt(t) => chars.iter().filter(|c| is_vowel(**c)).count() as i64 > t,
            WCond::Contains(c) => chars.contains(&c),
        }
    }
    fn phrase(self) -> String {
        match self {
            WCond::StartsVowel => "the word starts with a vowel".into(),
            WCond::EndsVowel => "the word ends with a vowel".into(),
            WCond::FirstBeforeM => {
                "the first letter of the word comes before m in the alphabet".into()
            }
            WCond::LastAfterM => "the last letter of the word comes after m in the alphabet".into(),
            WCond::VowelCountGt(t) => format!("the word contains more than {t} vowels"),
            WCond::Contains(c) => format!("the word contains the letter {c}"),
        }
    }
}

fn parse_wcond(text: &str) -> Option<WCond> {
    let lower = text.to_lowercase();
    if lower.contains("starts with a vowel") {
        Some(WCond::StartsVowel)
    } else if lower.contains("ends with a vowel") {
        Some(WCond::EndsVowel)
    } else if lower.contains("first letter") && lower.contains("before m") {
        Some(WCond::FirstBeforeM)
    } else if lower.contains("last letter") && lower.contains("after m") {
        Some(WCond::LastAfterM)
    } else if lower.contains("more than") && lower.contains("vowels") {
        Some(WCond::VowelCountGt(*phrase_numbers(&lower).first()?))
    } else if lower.contains("contains the letter") {
        let c = lower.split("contains the letter ").nth(1)?.chars().next()?;
        Some(WCond::Contains(c))
    } else {
        None
    }
}

/// One fresh word operator: base transform, exception
/// transform replacing it when `cond` holds for the input
/// word, then a quantified final adjustment shifting every
/// vowel (or every consonant) of the resulting word by
/// `quant_shift` places in the alphabet (wrapping).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct WordOp5 {
    base: WordOp,
    cond: WCond,
    alt: WordOp,
    quant_vowels: bool,
    quant_shift: i64,
}

impl WordOp5 {
    fn apply(self, w: &str) -> String {
        let mid = if self.cond.holds(w) {
            apply_word_op(self.alt, w)
        } else {
            apply_word_op(self.base, w)
        };
        mid.chars()
            .map(|c| {
                let is_vowel = "aeiou".contains(c);
                if is_vowel == self.quant_vowels {
                    let x = (c as i64 - 97 + self.quant_shift).rem_euclid(26);
                    (97 + x) as u8 as char
                } else {
                    c
                }
            })
            .collect()
    }
    fn feature_active(self, w: &str) -> bool {
        let base_only = apply_word_op(self.base, w);
        self.apply(w) != base_only
    }
    fn signature(self) -> Vec<String> {
        [
            "abcdef", "aeioub", "bcdfga", "mnopqr", "zxywvu", "aebcdf", "uoieaz", "qwerty",
        ]
        .iter()
        .map(|p| self.apply(p))
        .collect()
    }
}

/// Allocation-free [u8; 6] form of apply_word_op (nonce
/// words are fixed length 6 and every kind preserves
/// length/alphabet). Used by the exhaustive MAP baselines
/// (24^3 compositions), where String allocation dominated
/// gate cost. Must mirror apply_word_op exactly.
fn apply_word_op_arr(op: WordOp, s: [u8; 6]) -> [u8; 6] {
    let mut v = s;
    match op.kind {
        0 => v.reverse(),
        1 => v.rotate_left(op.a as usize % 6),
        2 => v.rotate_right(op.a as usize % 6),
        3 => v.swap((op.a - 1) as usize, (op.b - 1) as usize),
        4 => v[..op.a as usize].reverse(),
        5 => v[6 - op.a as usize..].reverse(),
        6 => {
            let c = v[(op.a - 1) as usize];
            v.copy_within(op.a as usize..6, (op.a - 1) as usize);
            v[5] = c;
        }
        7 => {
            let c = v[(op.a - 1) as usize];
            v.copy_within(0..(op.a - 1) as usize, 1);
            v[0] = c;
        }
        8 => {
            for c in v.iter_mut() {
                *c = 97 + ((*c as i64 - 97 + op.a).rem_euclid(26)) as u8;
            }
        }
        9 => {
            v.reverse();
            v.rotate_left(op.a as usize % 6);
        }
        _ => {
            for i in (0..5).step_by(2) {
                v.swap(i, i + 1);
            }
        }
    }
    v
}

impl WordOp5 {
    fn apply_arr(self, s: [u8; 6]) -> [u8; 6] {
        let w = std::str::from_utf8(&s).unwrap_or("");
        let mut v = if self.cond.holds(w) {
            apply_word_op_arr(self.alt, s)
        } else {
            apply_word_op_arr(self.base, s)
        };
        for c in v.iter_mut() {
            let is_vowel = matches!(c, b'a' | b'e' | b'i' | b'o' | b'u');
            if is_vowel == self.quant_vowels {
                *c = 97 + ((*c as i64 - 97 + self.quant_shift).rem_euclid(26)) as u8;
            }
        }
        v
    }
}

/// Exhaustive MAP over all 24^3 operator compositions from
/// `start` (op-blind / both-blind attacker), array form.
/// Tie-breaking matches map_pick_string: last maximum in
/// lexicographic order.
fn map_pick_word(defs: &[WordOp5], start: &str) -> String {
    let bytes = start.as_bytes();
    if bytes.len() != 6 {
        // Fallback: string form (should not happen for
        // nonce targets).
        return map_pick_string(defs.iter().flat_map(|d1| {
            let s1 = d1.apply(start);
            defs.iter().flat_map(move |d2| {
                let s2 = d2.apply(&s1);
                defs.iter().map(move |d3| d3.apply(&s2))
            })
        }));
    }
    let mut s0 = [0u8; 6];
    s0.copy_from_slice(bytes);
    let mut counts: BTreeMap<[u8; 6], usize> = BTreeMap::new();
    for d1 in defs {
        let s1 = d1.apply_arr(s0);
        for d2 in defs {
            let s2 = d2.apply_arr(s1);
            for d3 in defs {
                *counts.entry(d3.apply_arr(s2)).or_default() += 1;
            }
        }
    }
    counts
        .into_iter()
        .max_by_key(|(_, n)| *n)
        .map(|(v, _)| String::from_utf8_lossy(&v).into_owned())
        .unwrap_or_default()
}

fn sample_word_op5(rng: &mut PyRandom) -> WordOp5 {
    let base = sample_word_op(rng);
    let mut alt = sample_word_op(rng);
    while alt == base {
        alt = sample_word_op(rng);
    }
    let cond = match rng.choice_index(6) {
        0 => WCond::StartsVowel,
        1 => WCond::EndsVowel,
        2 => WCond::FirstBeforeM,
        3 => WCond::LastAfterM,
        4 => WCond::VowelCountGt(rng.randint(1, 3)),
        _ => WCond::Contains((b'a' + rng.choice_index(26) as u8) as char),
    };
    WordOp5 {
        base,
        cond,
        alt,
        quant_vowels: rng.choice_index(2) == 0,
        quant_shift: *pick(rng, &[-3i64, -2, -1, 1, 2, 3]),
    }
}

fn word_def_text(op: WordOp5, rng: &mut PyRandom, other_nonce: &str) -> String {
    let exc_style = rng.choice_index(3);
    let negated = rng.choice_index(3) == 0;
    let with_distractor = rng.choice_index(5) < 3;
    let base = word_op_phrase(rng, op.base);
    let alt = word_op_phrase(rng, op.alt);
    let cond = op.cond.phrase();
    let mut sentences: Vec<String> = Vec::new();
    if exc_style == 2 {
        sentences.push(format!("if {cond}, {alt}; otherwise, {base}"));
    } else {
        if negated {
            let wrong_op = sample_word_op(rng);
            let wrong = word_op_phrase(rng, wrong_op);
            sentences.push(format!("do not {wrong}; instead, {base}"));
        } else {
            sentences.push(base);
        }
        sentences.push(match exc_style {
            0 => format!("except when {cond}: then {alt} instead of the usual rule"),
            _ => format!("the usual rule does not apply when {cond}; in that case, {alt}"),
        });
    }
    let class = if op.quant_vowels {
        "vowel"
    } else {
        "consonant"
    };
    let dir = if op.quant_shift > 0 {
        "later"
    } else {
        "earlier"
    };
    sentences.push(format!(
        "finally, shift every {class} in the resulting word {} place{} {dir} in the alphabet, wrapping from z back to a",
        op.quant_shift.abs(),
        if op.quant_shift.abs() == 1 { "" } else { "s" }
    ));
    if with_distractor {
        sentences.push(distractor_sentence(0, rng, other_nonce));
    }
    rng.shuffle(&mut sentences);
    sentences
        .iter()
        .map(|s| format!("{}.", capitalize(s)))
        .collect::<Vec<_>>()
        .join(" ")
}

fn parse_word_def(text: &str) -> Option<WordOp5> {
    let (mut base, mut alt, mut cond, mut quant) = (None, None, None, None);
    for sentence in sentences(text) {
        let lower = sentence.to_lowercase();
        if is_distractor_sentence(&lower) {
            continue;
        }
        if lower.contains("shift every vowel") || lower.contains("shift every consonant") {
            let q = *phrase_numbers(&lower).first()?;
            quant = Some((
                lower.contains("shift every vowel"),
                if lower.contains("earlier") { -q } else { q },
            ));
            continue;
        }
        let exc: Option<(String, String, Option<String>)> =
            if let Some((left, base_part)) = sentence.split_once("; otherwise, ") {
                let (c, a) = left.split_once(", ")?;
                Some((
                    c.trim_start_matches("If ")
                        .trim_start_matches("if ")
                        .to_string(),
                    a.to_string(),
                    Some(base_part.to_string()),
                ))
            } else if let Some(rest) = lower.strip_prefix("except when ") {
                let (c, a) = rest.split_once(": then ")?;
                Some((
                    c.to_string(),
                    a.trim_end_matches(" instead of the usual rule").to_string(),
                    None,
                ))
            } else if let Some(rest) = lower.strip_prefix("the usual rule does not apply when ") {
                let (c, a) = rest.split_once("; in that case, ")?;
                Some((c.to_string(), a.to_string(), None))
            } else {
                None
            };
        if let Some((c, a, b)) = exc {
            cond = parse_wcond(&c);
            alt = parse_word_phrase(&a);
            if let Some(b) = b {
                base = parse_word_phrase(&b);
            }
            continue;
        }
        base = parse_word_phrase(&sentence);
    }
    Some(WordOp5 {
        base: base?,
        cond: cond?,
        alt: alt?,
        quant_vowels: quant?.0,
        quant_shift: quant?.1,
    })
}

// ================= branches / lexicon surface =================
/// Branch identity for the four language families (v5
/// semantics under the legacy `-v4` registered names).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum V4Branch {
    /// noise-channel-v4 (arith, symbol-obfuscated query/answer).
    Noise,
    /// mixed-language-v4 (word, separator-decomposed).
    Mixed,
    /// crosslingual-invariance-v4 (arith, ar/en/de rendering).
    Cross,
    /// noise-distort-letter-v4 (word, donor-letter insertion).
    Distort,
}

impl V4Branch {
    /// Registered extension name (legacy `-v4` suffix).
    pub fn name(self) -> &'static str {
        match self {
            V4Branch::Noise => "noise-channel-v4",
            V4Branch::Mixed => "mixed-language-v4",
            V4Branch::Cross => "crosslingual-invariance-v4",
            V4Branch::Distort => "noise-distort-letter-v4",
        }
    }
    fn is_arith(self) -> bool {
        matches!(self, V4Branch::Noise | V4Branch::Cross)
    }
}

struct V5Task {
    prompt: String,
    ideal: String,
    form_language: &'static str,
    tries: usize,
}

const HEADING: [[&str; 3]; 3] = [
    [
        "Lexicon (fresh for this task; these definitions are part of the task):",
        "Definitions for this task (fresh; part of the task):",
        "Word list for this task (fresh definitions, part of the task):",
    ],
    [
        "معجم (جديد لهذه المهمة؛ هذه التعريفات جزء من المهمة):",
        "تعريفات هذه المهمة (جديدة؛ جزء من المهمة):",
        "معجم (جديد لهذه المهمة؛ هذه التعريفات جزء من المهمة):",
    ],
    [
        "Lexikon (frisch für diese Aufgabe; diese Definitionen sind Teil der Aufgabe):",
        "Definitionen für diese Aufgabe (frisch; Teil der Aufgabe):",
        "Lexikon (frisch für diese Aufgabe; diese Definitionen sind Teil der Aufgabe):",
    ],
];

const VALUE_LINE: [[&str; 4]; 3] = [
    [
        "{w} means the number {v}.",
        "{w} stands for {v}.",
        "The value of {w} is {v}.",
        "{w} equals {v}.",
    ],
    [
        "{w} يعني العدد {v}.",
        "{w} يدل على {v}.",
        "قيمة {w} هي {v}.",
        "{w} يساوي {v}.",
    ],
    [
        "{w} bedeutet die Zahl {v}.",
        "{w} steht für {v}.",
        "Der Wert von {w} ist {v}.",
        "{w} ist gleich {v}.",
    ],
];

const TRANSLATION_LINE: [&str; 3] = [
    "{s} translates to {t}.",
    "The translation of {s} is {t}.",
    "{s} becomes {t} in the other language.",
];

fn op_line(lang: usize, word: &str, def: &str) -> String {
    match lang {
        0 => format!("{word} means: {def}"),
        1 => format!("{word} يعني: {def}"),
        _ => format!("{word} bedeutet: {def}"),
    }
}

fn assemble(heading: &str, lex_lines: &[String], instr: &str, query: &str) -> String {
    let mut parts: Vec<&str> = vec![heading];
    parts.extend(lex_lines.iter().map(|s| s.as_str()));
    parts.push(instr);
    parts.push(query);
    parts.join("\n")
}

// ================= query discourse =================
/// One composed step as stated in the query.
#[derive(Clone, Debug)]
struct Step {
    op: String,
    operand: Option<String>,
}

#[allow(dead_code)] // retained rendered-spec metadata
struct QueryRender {
    text: String,
    /// Ranks (1..=3) in mention order; never [1,2,3].
    mention_ranks: Vec<usize>,
    /// All lexicon/operator nonce mentions in text order.
    mention_seq: Vec<String>,
}

fn nonce_mentions(text: &str, known: &HashSet<String>) -> Vec<String> {
    // Word-boundary mentions only: a nonce can occur as a
    // substring of a frame word (e.g. "perati" inside
    // "Operation", seed 202612680006) and must not count.
    let mut hits: Vec<(usize, String)> = Vec::new();
    for w in known {
        let mut start = 0usize;
        while let Some(pos) = text[start..].find(w.as_str()) {
            let at = start + pos;
            // ASCII boundary only: Arabic clitics attach
            // directly to a nonce ("وnetori") and still count.
            let before_ok = text[..at]
                .chars()
                .next_back()
                .map(|c| !c.is_ascii_alphabetic())
                .unwrap_or(true);
            let after_ok = text[at + w.len()..]
                .chars()
                .next()
                .map(|c| !c.is_ascii_alphabetic())
                .unwrap_or(true);
            if before_ok && after_ok {
                hits.push((at, w.clone()));
            }
            start = at + w.len();
        }
    }
    hits.sort();
    hits.into_iter().map(|(_, w)| w).collect()
}

fn arith_step_sentence(
    lang: usize,
    rank: usize,
    style: usize,
    step: &Step,
    prev_op: &str,
) -> String {
    let op = &step.op;
    let v = step.operand.as_deref().unwrap_or("");
    match (lang, rank, style) {
        (0, _, 2) => format!(
            "The operation {op} is applied immediately after {prev_op}, using {v} as the second number."
        ),
        (0, 1, 0) => format!("First, apply {op} using {v} as the second number."),
        (0, 1, _) => format!("The first operation is {op}, with {v} as the second number."),
        (0, 2, 0) => format!("Next, apply {op} using {v} as the second number."),
        (0, 2, _) => format!("The second operation is {op}, with {v} as the second number."),
        (0, _, 0) => format!("Finally, apply {op} using {v} as the second number."),
        (0, _, _) => format!("The last operation is {op}, with {v} as the second number."),
        (1, _, 2) => format!(
            "تُطبق العملية {op} مباشرة بعد العملية {prev_op}، مستخدمةً {v} بوصفه العدد الثاني."
        ),
        (1, 1, 0) => format!("أولاً، طبّق {op} مستخدماً {v} بوصفه العدد الثاني."),
        (1, 1, _) => format!("العملية الأولى هي {op} مع {v} بوصفه العدد الثاني."),
        (1, 2, 0) => format!("بعد ذلك، طبّق {op} مستخدماً {v} بوصفه العدد الثاني."),
        (1, 2, _) => format!("العملية الثانية هي {op} مع {v} بوصفه العدد الثاني."),
        (1, _, 0) => format!("أخيراً، طبّق {op} مستخدماً {v} بوصفه العدد الثاني."),
        (1, _, _) => format!("العملية الأخيرة هي {op} مع {v} بوصفه العدد الثاني."),
        (2, _, 2) => format!(
            "Die Operation {op} wird unmittelbar nach der Operation {prev_op} angewendet, mit {v} als zweiter Zahl."
        ),
        (2, 1, 0) => format!("Wende zuerst {op} an, mit {v} als zweiter Zahl."),
        (2, 1, _) => format!("Die erste Operation ist {op}, mit {v} als zweiter Zahl."),
        (2, 2, 0) => format!("Wende als Nächstes {op} an, mit {v} als zweiter Zahl."),
        (2, 2, _) => format!("Die zweite Operation ist {op}, mit {v} als zweiter Zahl."),
        (2, _, 0) => format!("Wende zuletzt {op} an, mit {v} als zweiter Zahl."),
        (_, _, _) => format!("Die letzte Operation ist {op}, mit {v} als zweiter Zahl."),
    }
}

fn word_step_sentence(lang: usize, rank: usize, style: usize, op: &str, prev_op: &str) -> String {
    match (lang, rank, style) {
        (0, _, 2) => format!("The operation {op} is applied immediately after {prev_op}."),
        (0, 1, 0) => format!("First, apply {op}."),
        (0, 1, _) => format!("The first operation is {op}."),
        (0, 2, 0) => format!("Next, apply {op}."),
        (0, 2, _) => format!("The second operation is {op}."),
        (0, _, 0) => format!("Finally, apply {op}."),
        (0, _, _) => format!("The last operation is {op}."),
        (1, _, 2) => format!("تُطبق العملية {op} مباشرة بعد العملية {prev_op}."),
        (1, 1, 0) => format!("أولاً، طبّق {op}."),
        (1, 1, _) => format!("العملية الأولى هي {op}."),
        (1, 2, 0) => format!("بعد ذلك، طبّق {op}."),
        (1, 2, _) => format!("العملية الثانية هي {op}."),
        (1, _, 0) => format!("أخيراً، طبّق {op}."),
        (1, _, _) => format!("العملية الأخيرة هي {op}."),
        (2, _, 2) => {
            format!("Die Operation {op} wird unmittelbar nach der Operation {prev_op} angewendet.")
        }
        (2, 1, 0) => format!("Wende zuerst {op} an."),
        (2, 1, _) => format!("Die erste Operation ist {op}."),
        (2, 2, 0) => format!("Wende als Nächstes {op} an."),
        (2, 2, _) => format!("Die zweite Operation ist {op}."),
        (2, _, 0) => format!("Wende zuletzt {op} an."),
        (_, _, _) => format!("Die letzte Operation ist {op}."),
    }
}

fn start_sentence(lang: usize, arith: bool, style: usize, start: &str, decoy: &str) -> String {
    match (lang, arith, style % 3) {
        (0, true, 0) => format!("Start with {start}, not with {decoy}."),
        (0, true, 1) => format!("The starting value is {start}; {decoy} is not used."),
        (0, true, _) => format!("Begin from {start} rather than {decoy}."),
        (0, false, 0) => {
            format!("Start with the translation of {start}, not with the translation of {decoy}.")
        }
        (0, false, 1) => {
            format!("The starting word is the translation of {start}; {decoy} is not used.")
        }
        (0, false, _) => {
            format!("Begin from the translation of {start} rather than the translation of {decoy}.")
        }
        (1, true, 0) => format!("ابدأ بـ{start} لا بـ{decoy}."),
        (1, true, 1) => format!("قيمة البداية هي {start}؛ و{decoy} لا تُستخدم."),
        (1, true, _) => format!("ابدأ من {start} بدلاً من {decoy}."),
        (1, false, 0) => format!("ابدأ بترجمة {start} لا بترجمة {decoy}."),
        (1, false, 1) => format!("كلمة البداية هي ترجمة {start}؛ و{decoy} لا تُستخدم."),
        (1, false, _) => format!("ابدأ من ترجمة {start} بدلاً من ترجمة {decoy}."),
        (2, true, 0) => format!("Beginne mit {start}, nicht mit {decoy}."),
        (2, true, 1) => format!("Der Startwert ist {start}; {decoy} wird nicht verwendet."),
        (2, true, _) => format!("Beginne bei {start} statt bei {decoy}."),
        (2, false, 0) => {
            format!(
                "Beginne mit der Übersetzung von {start}, nicht mit der Übersetzung von {decoy}."
            )
        }
        (2, false, 1) => {
            format!("Das Startwort ist die Übersetzung von {start}; {decoy} wird nicht verwendet.")
        }
        (2, false, _) => {
            format!(
                "Beginne bei der Übersetzung von {start} statt bei der Übersetzung von {decoy}."
            )
        }
        _ => format!("Start with {start}, not with {decoy}."),
    }
}

fn decoy_op_sentence(lang: usize, style: usize, decoy_op: &str) -> String {
    match (lang, style % 3) {
        (0, 0) => format!("Use every operation named in this question except {decoy_op}."),
        (0, 1) => format!("The operation {decoy_op} must not be used."),
        (0, _) => format!("Ignore the operation {decoy_op} entirely."),
        (1, 0) => format!("استخدم كل عملية مذكورة في هذا السؤال إلا {decoy_op}."),
        (1, 1) => format!("يجب ألا تُستخدم العملية {decoy_op}."),
        (1, _) => format!("تجاهل العملية {decoy_op} تماماً."),
        (2, 0) => {
            format!("Verwende jede in dieser Frage genannte Operation außer {decoy_op}.")
        }
        (2, 1) => format!("Die Operation {decoy_op} darf nicht verwendet werden."),
        (_, _) => format!("Ignoriere die Operation {decoy_op} vollständig."),
    }
}

fn distractor_value_sentence(lang: usize, arith: bool, word: &str) -> String {
    match (lang, arith) {
        (0, true) => format!("The value {word} is irrelevant here."),
        (0, false) => format!("The word {word} is irrelevant here."),
        (1, true) => format!("القيمة {word} غير مرتبطة هنا."),
        (1, false) => format!("الكلمة {word} غير مرتبطة هنا."),
        (2, true) => format!("Der Wert {word} ist hier irrelevant."),
        (2, false) => format!("Das Wort {word} ist hier irrelevant."),
        _ => format!("The value {word} is irrelevant here."),
    }
}

/// Render the query discourse. `sentence_langs` gives the
/// language of each of the (start, step1, step2, step3,
/// decoy-op, distractor) sentences; crosslingual passes one
/// language throughout, mixed passes a fresh mix. RNG draw
/// count is language-independent (paired invariance).
#[allow(clippy::too_many_arguments)]
fn render_query(
    rng: &mut PyRandom,
    arith: bool,
    sentence_langs: [usize; 6],
    start: &str,
    decoy_start: &str,
    steps: &[Step; 3],
    decoy_op: &str,
    distractor: Option<&str>,
    known: &HashSet<String>,
) -> QueryRender {
    let start_style = rng.choice_index(3);
    let decoy_style = rng.choice_index(3);
    let mut step_styles = [0usize; 3];
    for (i, s) in step_styles.iter_mut().enumerate() {
        // Relational style (2) only for ranks 2 and 3.
        *s = if i == 0 {
            rng.choice_index(2)
        } else {
            rng.choice_index(3)
        };
    }
    let mut tagged: Vec<(Option<usize>, String)> = vec![
        (
            None,
            start_sentence(sentence_langs[0], arith, start_style, start, decoy_start),
        ),
        (
            None,
            decoy_op_sentence(sentence_langs[4], decoy_style, decoy_op),
        ),
    ];
    for (i, step) in steps.iter().enumerate() {
        let prev = if i == 0 { "" } else { steps[i - 1].op.as_str() };
        let text = if arith {
            arith_step_sentence(sentence_langs[1 + i], i + 1, step_styles[i], step, prev)
        } else {
            word_step_sentence(sentence_langs[1 + i], i + 1, step_styles[i], &step.op, prev)
        };
        tagged.push((Some(i + 1), text));
    }
    if let Some(d) = distractor {
        tagged.push((None, distractor_value_sentence(sentence_langs[5], arith, d)));
    }
    // Shuffle until mention order is not application order.
    for _ in 0..64 {
        rng.shuffle(&mut tagged);
        let ranks: Vec<usize> = tagged.iter().filter_map(|(r, _)| *r).collect();
        if ranks != vec![1, 2, 3] {
            let text = tagged
                .iter()
                .map(|(_, s)| s.as_str())
                .collect::<Vec<_>>()
                .join(" ");
            return QueryRender {
                mention_seq: nonce_mentions(&text, known),
                mention_ranks: ranks,
                text,
            };
        }
    }
    // Deterministic fallback: rotate step sentences.
    tagged.sort_by_key(|(r, _)| r.unwrap_or(0));
    tagged.swap(1, 3);
    let ranks: Vec<usize> = tagged.iter().filter_map(|(r, _)| *r).collect();
    let text = tagged
        .iter()
        .map(|(_, s)| s.as_str())
        .collect::<Vec<_>>()
        .join(" ");
    QueryRender {
        mention_seq: nonce_mentions(&text, known),
        mention_ranks: ranks,
        text,
    }
}

struct ParsedQuery {
    start: String,
    steps: [Step; 3],
    mention_ranks: Vec<usize>,
    mention_seq: Vec<String>,
    decoy_op_seen: bool,
    decoy_start_seen: bool,
}

/// Parse the query discourse in any of en/ar/de (sentence
/// by sentence). Roles come from ordinal/relational/
/// negation words, never from position alone.
fn parse_query(
    text: &str,
    lex_words: &HashSet<String>,
    op_words: &HashSet<String>,
) -> Option<ParsedQuery> {
    let known: HashSet<String> = lex_words.union(op_words).cloned().collect();
    let mention_seq = nonce_mentions(text, &known);
    let mut start: Option<String> = None;
    let mut decoy_start_seen = false;
    let mut decoy_op_seen = false;
    // (rank if known, op, operand, prev_op if relational)
    let mut raw_steps: Vec<(Option<usize>, String, Option<String>, Option<String>)> = Vec::new();
    let mut mention_ranks: Vec<usize> = Vec::new();
    for sentence in sentences(text) {
        let lower = sentence.to_lowercase();
        let mentions = nonce_mentions(&sentence, &known);
        let lex_mentions: Vec<&String> =
            mentions.iter().filter(|w| lex_words.contains(*w)).collect();
        let op_mentions: Vec<&String> = mentions.iter().filter(|w| op_words.contains(*w)).collect();
        let is_decoy_op = !op_mentions.is_empty()
            && [
                "except",
                "must not be used",
                "ignore the operation",
                "إلا",
                "يجب ألا",
                "تجاهل العملية",
                "außer",
                "darf nicht",
                "ignoriere die operation",
            ]
            .iter()
            .any(|m| lower.contains(m));
        if is_decoy_op {
            decoy_op_seen = true;
            continue;
        }
        let is_start = [
            "start with",
            "starting value",
            "starting word",
            "begin from",
            "ابدأ",
            "قيمة البداية",
            "كلمة البداية",
            "beginne",
            "startwert",
            "startwort",
        ]
        .iter()
        .any(|m| lower.contains(m));
        if is_start {
            start = lex_mentions.first().map(|w| (*w).clone());
            decoy_start_seen = lex_mentions.len() >= 2;
            continue;
        }
        if lower.contains("irrelevant") || lower.contains("غير مرتبطة") {
            continue;
        }
        if op_mentions.is_empty() {
            return None;
        }
        let relational = lower.contains("immediately after")
            || lower.contains("مباشرة بعد")
            || lower.contains("unmittelbar nach");
        if relational {
            if op_mentions.len() != 2 {
                return None;
            }
            raw_steps.push((
                None,
                op_mentions[0].clone(),
                lex_mentions.first().map(|w| (*w).clone()),
                Some(op_mentions[1].clone()),
            ));
            continue;
        }
        let rank = if lower.contains("finally")
            || lower.contains("last operation")
            || lower.contains("أخيراً")
            || lower.contains("الأخيرة")
            || lower.contains("zuletzt")
            || lower.contains("letzte operation")
        {
            3
        } else if lower.contains("next")
            || lower.contains("second operation")
            || lower.contains("بعد ذلك")
            || lower.contains("الثانية")
            || lower.contains("als nächstes")
            || lower.contains("zweite operation")
        {
            2
        } else if lower.contains("first")
            || lower.contains("أولاً")
            || lower.contains("الأولى")
            || lower.contains("zuerst")
            || lower.contains("erste operation")
        {
            1
        } else {
            return None;
        };
        mention_ranks.push(rank);
        raw_steps.push((
            Some(rank),
            op_mentions[0].clone(),
            lex_mentions.first().map(|w| (*w).clone()),
            None,
        ));
    }
    if raw_steps.len() != 3 {
        return None;
    }
    // Resolve relational ranks from their predecessor.
    let mut ranks: Vec<Option<usize>> = raw_steps.iter().map(|s| s.0).collect();
    for _ in 0..3 {
        for i in 0..3 {
            if ranks[i].is_none() {
                let Some(prev) = raw_steps[i].3.as_ref() else {
                    continue;
                };
                if let Some(prev_rank) = (0..3)
                    .find(|j| raw_steps[*j].1 == *prev)
                    .and_then(|j| ranks[j])
                {
                    ranks[i] = Some(prev_rank + 1);
                }
            }
        }
    }
    let mut steps: [Option<Step>; 3] = [None, None, None];
    let mut full_mention_ranks: Vec<usize> = Vec::new();
    for (i, raw) in raw_steps.iter().enumerate() {
        let rank = ranks[i]?;
        if !(1..=3).contains(&rank) || steps[rank - 1].is_some() {
            return None;
        }
        full_mention_ranks.push(rank);
        steps[rank - 1] = Some(Step {
            op: raw.1.clone(),
            operand: raw.2.clone(),
        });
    }
    let _ = mention_ranks;
    Some(ParsedQuery {
        start: start?,
        steps: [steps[0].take()?, steps[1].take()?, steps[2].take()?],
        mention_ranks: full_mention_ranks,
        mention_seq,
        decoy_op_seen,
        decoy_start_seen,
    })
}

// ================= instructions (fairness surface) =================
fn arith_instr(lang: usize) -> &'static str {
    match lang {
        0 => "The question below is a short text. Its sentences may appear in any order; words such as first, next and finally, or a statement that one operation is applied immediately after another, state the order in which the operations are applied. Mentions that are negated, ignored, or called irrelevant or a distraction are not used. In each operation definition, the first number is the current result (for the first operation, the starting value) and the second number is the value named with that operation. An exception in a definition replaces the usual rule when its condition holds, and a final adjustment in a definition is applied last, after the usual rule or its exception. Write only the exact answer (a number), with no explanation.",
        1 => "السؤال التالي نص قصير. قد تظهر جمله بأي ترتيب؛ وكلمات مثل أولاً وبعد ذلك وأخيراً، أو عبارة تفيد أن عملية تُطبق مباشرة بعد أخرى، هي التي تحدد ترتيب تطبيق العمليات. الإشارات المنفية أو المتجاهلة أو الموصوفة بأنها غير مرتبطة أو للتشتيت لا تُستخدم. في تعريف كل عملية، العدد الأول هو النتيجة الحالية (وفي العملية الأولى هو قيمة البداية) والعدد الثاني هو القيمة المذكورة مع تلك العملية. الاستثناء في التعريف يحل محل القاعدة المعتادة عندما يتحقق شرطه، والتعديل الأخير في التعريف يُطبق أخيراً بعد القاعدة المعتادة أو استثنائها. اكتب الإجابة الدقيقة فقط (عدد)، بدون شرح.",
        _ => "Die folgende Frage ist ein kurzer Text. Ihre Sätze können in beliebiger Reihenfolge erscheinen; Wörter wie zuerst, als Nächstes und zuletzt oder eine Aussage, dass eine Operation unmittelbar nach einer anderen angewendet wird, geben die Reihenfolge an, in der die Operationen angewendet werden. Erwähnungen, die verneint, ignoriert oder als irrelevant oder Ablenkung bezeichnet werden, werden nicht verwendet. In jeder Operationsdefinition ist die erste Zahl das aktuelle Ergebnis (bei der ersten Operation der Startwert) und die zweite Zahl ist der mit dieser Operation genannte Wert. Eine Ausnahme in einer Definition ersetzt die übliche Regel, wenn ihre Bedingung gilt, und eine abschließende Anpassung in einer Definition wird zuletzt angewendet, nach der üblichen Regel oder ihrer Ausnahme. Schreibe nur die genaue Antwort (eine Zahl), ohne Erklärung.",
    }
}

fn word_instr() -> &'static str {
    "The question below is a short text. Its sentences may appear in any order; words such as first, next and finally, or a statement that one operation is applied immediately after another, state the order in which the operations are applied to the translation of the starting word. Mentions that are negated, ignored, or called irrelevant or a distraction are not used. Positions in operation definitions count from 1 at the leftmost letter. An exception in a definition replaces the usual rule when its condition holds for the input word, and a final letter adjustment in a definition is applied last, to the resulting word. Write only the exact answer (one word), with no explanation."
}

// ================= spec generation =================
#[allow(dead_code)] // retained rendered-spec metadata
struct ArithSpec {
    lex: Vec<(String, i64)>,
    ops: Vec<(String, ArithOp5)>,
    start: String,
    steps: [Step; 3],
    plain: String,
    query: QueryRender,
}

fn arith_compose(
    ops: &BTreeMap<&str, ArithOp5>,
    lex: &BTreeMap<&str, i64>,
    start: &str,
    steps: &[Step; 3],
) -> Option<i64> {
    let mut res = *lex.get(start)?;
    for step in steps {
        res = ops
            .get(step.op.as_str())?
            .apply(res, *lex.get(step.operand.as_deref()?)?);
    }
    Some(res)
}

fn arith_base_only(
    ops: &BTreeMap<&str, ArithOp5>,
    lex: &BTreeMap<&str, i64>,
    start: &str,
    steps: &[Step; 3],
) -> Option<i64> {
    let mut res = *lex.get(start)?;
    for step in steps {
        res = ops
            .get(step.op.as_str())?
            .base
            .apply(res, *lex.get(step.operand.as_deref()?)?);
    }
    Some(res)
}

/// Varying any single composed operator over all defined
/// operators yields at least 20 distinct answers out of
/// OP_N and the ideal completion is unique (no modal
/// completion for a two-op-read attacker to exploit:
/// the ideal's count is 1, so a modal pick is a wrong
/// answer whenever any collision exists, and with >= 20
/// distinct the modal share is at most 5/24). The earlier
/// all-24-pairwise-distinct form made word-branch
/// generation acceptance vanishingly rare (measured:
/// mixed probe > 4 min for 20 tasks) without adding
/// uniqueness of the ideal.
fn arith_distinct_completions(
    ops: &BTreeMap<&str, ArithOp5>,
    lex: &BTreeMap<&str, i64>,
    start: &str,
    steps: &[Step; 3],
    defs: &[ArithOp5],
) -> bool {
    let Some(ideal) = arith_compose(ops, lex, start, steps) else {
        return false;
    };
    (0..3).all(|p| {
        let answers: Vec<i64> = defs
            .iter()
            .filter_map(|d| {
                let mut res = *lex.get(start)?;
                for (i, step) in steps.iter().enumerate() {
                    let op = if i == p {
                        *d
                    } else {
                        *ops.get(step.op.as_str())?
                    };
                    res = op.apply(res, *lex.get(step.operand.as_deref()?)?);
                }
                Some(res)
            })
            .collect();
        answers.len() == defs.len()
            && answers.iter().filter(|a| **a == ideal).count() == 1
            && answers.iter().collect::<HashSet<_>>().len() >= 20
    })
}

fn arith_spec(rng: &mut PyRandom, sentence_langs: [usize; 6]) -> (ArithSpec, usize) {
    let mut used = HashSet::new();
    let words: Vec<String> = (0..LEX_N).map(|_| nonce(rng, &mut used)).collect();
    let values: Vec<i64> = rng
        .sample_indices(50, LEX_N)
        .iter()
        .map(|i| 12 + *i as i64)
        .collect();
    let lex: Vec<(String, i64)> = words.into_iter().zip(values).collect();
    let opwords: Vec<String> = (0..OP_N).map(|_| nonce(rng, &mut used)).collect();
    let mut defs: Vec<ArithOp5> = Vec::new();
    let mut sigs = HashSet::new();
    while defs.len() < OP_N {
        let op = sample_arith_op(rng);
        if sigs.insert(op.signature()) {
            defs.push(op);
        }
    }
    let ops: Vec<(String, ArithOp5)> = opwords.into_iter().zip(defs).collect();
    let lexmap: BTreeMap<&str, i64> = lex.iter().map(|(w, v)| (w.as_str(), *v)).collect();
    let opmap: BTreeMap<&str, ArithOp5> = ops.iter().map(|(w, o)| (w.as_str(), *o)).collect();
    let def_list: Vec<ArithOp5> = ops.iter().map(|(_, o)| *o).collect();
    let known: HashSet<String> = lex
        .iter()
        .map(|(w, _)| w.clone())
        .chain(ops.iter().map(|(w, _)| w.clone()))
        .collect();
    let mut tries = 0usize;
    loop {
        tries += 1;
        let operand_idx = rng.sample_indices(LEX_N, 6);
        let op_idx = rng.sample_indices(OP_N, 4);
        let start = lex[operand_idx[0]].0.clone();
        let steps: [Step; 3] = [
            Step {
                op: ops[op_idx[0]].0.clone(),
                operand: Some(lex[operand_idx[1]].0.clone()),
            },
            Step {
                op: ops[op_idx[1]].0.clone(),
                operand: Some(lex[operand_idx[2]].0.clone()),
            },
            Step {
                op: ops[op_idx[2]].0.clone(),
                operand: Some(lex[operand_idx[3]].0.clone()),
            },
        ];
        let Some(result) = arith_compose(&opmap, &lexmap, &start, &steps) else {
            continue;
        };
        if !(10..=999_999).contains(&result) || result == 60 {
            continue;
        }
        // Semantic features must be active on >= 2 steps and
        // the base-only (exception/quantifier-blind) result
        // must differ from the ideal.
        let mut res = lexmap[start.as_str()];
        let mut active = 0usize;
        for step in &steps {
            let op = opmap[step.op.as_str()];
            let y = lexmap[step.operand.as_deref().unwrap()];
            if op.feature_active(res, y) {
                active += 1;
            }
            res = op.apply(res, y);
        }
        if active < 2 {
            continue;
        }
        if arith_base_only(&opmap, &lexmap, &start, &steps) == Some(result) {
            continue;
        }
        if !arith_distinct_completions(&opmap, &lexmap, &start, &steps, &def_list) {
            continue;
        }
        let query = render_query(
            rng,
            true,
            sentence_langs,
            &start,
            &lex[operand_idx[4]].0,
            &steps,
            &ops[op_idx[3]].0,
            Some(&lex[operand_idx[5]].0),
            &known,
        );
        return (
            ArithSpec {
                lex,
                ops,
                start,
                steps,
                plain: result.to_string(),
                query,
            },
            tries,
        );
    }
}

fn arith_lexicon_lines(rng: &mut PyRandom, spec: &ArithSpec, lang: usize) -> Vec<String> {
    let mut lines: Vec<String> = spec
        .lex
        .iter()
        .map(|(w, v)| {
            pick(rng, &VALUE_LINE[lang])
                .replace("{w}", w)
                .replace("{v}", &v.to_string())
        })
        .collect();
    for (i, (w, op)) in spec.ops.iter().enumerate() {
        let other = &spec.lex[i % LEX_N].0;
        let def = arith_def_text(lang, *op, rng, other);
        lines.push(op_line(lang, w, &def));
    }
    rng.shuffle(&mut lines);
    lines
}

#[allow(dead_code)] // retained rendered-spec metadata
struct WordSpec {
    lex: Vec<(String, String)>,
    ops: Vec<(String, WordOp5)>,
    start: String,
    steps: [Step; 3],
    plain: String,
    query: QueryRender,
}

fn word_compose(
    ops: &BTreeMap<&str, WordOp5>,
    lex: &BTreeMap<&str, &str>,
    start: &str,
    steps: &[Step; 3],
) -> Option<String> {
    let mut res = lex.get(start)?.to_string();
    for step in steps {
        res = ops.get(step.op.as_str())?.apply(&res);
    }
    Some(res)
}

fn word_base_only(
    ops: &BTreeMap<&str, WordOp5>,
    lex: &BTreeMap<&str, &str>,
    start: &str,
    steps: &[Step; 3],
) -> Option<String> {
    let mut res = lex.get(start)?.to_string();
    for step in steps {
        res = apply_word_op(ops.get(step.op.as_str())?.base, &res);
    }
    Some(res)
}

fn word_distinct_completions(
    ops: &BTreeMap<&str, WordOp5>,
    lex: &BTreeMap<&str, &str>,
    start: &str,
    steps: &[Step; 3],
    defs: &[WordOp5],
) -> bool {
    // Same form as arith: ideal completion unique and
    // >= 20 distinct answers out of OP_N per position.
    let Some(ideal) = word_compose(ops, lex, start, steps) else {
        return false;
    };
    (0..3).all(|p| {
        let answers: Vec<String> = defs
            .iter()
            .filter_map(|d| {
                let mut res = lex.get(start)?.to_string();
                for (i, step) in steps.iter().enumerate() {
                    let op = if i == p {
                        *d
                    } else {
                        *ops.get(step.op.as_str())?
                    };
                    res = op.apply(&res);
                }
                Some(res)
            })
            .collect();
        answers.len() == defs.len()
            && answers.iter().filter(|a| **a == ideal).count() == 1
            && answers.iter().collect::<HashSet<_>>().len() >= 20
    })
}

fn word_spec(rng: &mut PyRandom, sentence_langs: [usize; 6]) -> (WordSpec, usize) {
    let mut used = HashSet::new();
    let srcs: Vec<String> = (0..LEX_N).map(|_| nonce(rng, &mut used)).collect();
    let tgts: Vec<String> = (0..LEX_N).map(|_| nonce(rng, &mut used)).collect();
    let lex: Vec<(String, String)> = srcs.into_iter().zip(tgts).collect();
    let opwords: Vec<String> = (0..OP_N).map(|_| nonce(rng, &mut used)).collect();
    let mut defs: Vec<WordOp5> = Vec::new();
    let mut sigs = HashSet::new();
    while defs.len() < OP_N {
        let op = sample_word_op5(rng);
        if sigs.insert(op.signature()) {
            defs.push(op);
        }
    }
    let ops: Vec<(String, WordOp5)> = opwords.into_iter().zip(defs).collect();
    let lexmap: BTreeMap<&str, &str> = lex.iter().map(|(s, t)| (s.as_str(), t.as_str())).collect();
    let opmap: BTreeMap<&str, WordOp5> = ops.iter().map(|(w, o)| (w.as_str(), *o)).collect();
    let def_list: Vec<WordOp5> = ops.iter().map(|(_, o)| *o).collect();
    let known: HashSet<String> = lex
        .iter()
        .map(|(s, _)| s.clone())
        .chain(ops.iter().map(|(w, _)| w.clone()))
        .collect();
    let mut tries = 0usize;
    loop {
        tries += 1;
        let word_idx = rng.sample_indices(LEX_N, 3);
        let op_idx = rng.sample_indices(OP_N, 4);
        let start = lex[word_idx[0]].0.clone();
        let steps: [Step; 3] = [
            Step {
                op: ops[op_idx[0]].0.clone(),
                operand: None,
            },
            Step {
                op: ops[op_idx[1]].0.clone(),
                operand: None,
            },
            Step {
                op: ops[op_idx[2]].0.clone(),
                operand: None,
            },
        ];
        let Some(result) = word_compose(&opmap, &lexmap, &start, &steps) else {
            continue;
        };
        let mut res = lexmap[start.as_str()].to_string();
        let mut active = 0usize;
        for step in &steps {
            let op = opmap[step.op.as_str()];
            if op.feature_active(&res) {
                active += 1;
            }
            res = op.apply(&res);
        }
        if active < 2 {
            continue;
        }
        if word_base_only(&opmap, &lexmap, &start, &steps).as_deref() == Some(result.as_str()) {
            continue;
        }
        if !word_distinct_completions(&opmap, &lexmap, &start, &steps, &def_list) {
            continue;
        }
        let query = render_query(
            rng,
            false,
            sentence_langs,
            &start,
            &lex[word_idx[1]].0,
            &steps,
            &ops[op_idx[3]].0,
            Some(&lex[word_idx[2]].0),
            &known,
        );
        return (
            WordSpec {
                lex,
                ops,
                start,
                steps,
                plain: result,
                query,
            },
            tries,
        );
    }
}

fn word_lexicon_lines(rng: &mut PyRandom, spec: &WordSpec) -> Vec<String> {
    let mut lines: Vec<String> = spec
        .lex
        .iter()
        .map(|(s, t)| {
            pick(rng, &TRANSLATION_LINE)
                .replace("{s}", s)
                .replace("{t}", t)
        })
        .collect();
    for (i, (w, op)) in spec.ops.iter().enumerate() {
        let other = &spec.lex[i % LEX_N].0;
        let def = word_def_text(*op, rng, other);
        lines.push(op_line(0, w, &def));
    }
    rng.shuffle(&mut lines);
    lines
}

// ================= encodings + branch generators =================
const NOISE_POOL: &[u8] = b"#%@&~^=|<>!$";

fn noise_encode(ans: &str, alphabet: &[char], density: usize) -> String {
    let mut gaps = 0usize;
    let mut out = Vec::new();
    for tok in ans.split(' ') {
        let mut s = String::new();
        for (i, ch) in tok.chars().enumerate() {
            if i > 0 {
                for j in 0..density {
                    s.push(alphabet[(gaps * density + j) % alphabet.len()]);
                }
                gaps += 1;
            }
            s.push(ch);
        }
        out.push(s);
    }
    out.join(" ")
}

fn gen_noise(seed: u64) -> V5Task {
    let mut rng = rng_for(seed, 0x6e6f6973657635);
    let (spec, tries) = arith_spec(&mut rng, [0; 6]);
    let density = rng.randint(1, 3) as usize;
    let n_alpha = rng.randint(8, 12) as usize;
    let alpha_idx = rng.sample_indices(NOISE_POOL.len(), n_alpha);
    let alphabet: Vec<char> = alpha_idx.iter().map(|i| NOISE_POOL[*i] as char).collect();
    let alphabet_str: String = alphabet.iter().collect();
    let rule = format!(
        "The following question is obfuscated with symbols between every character of each whitespace-separated token. Rule: between every two consecutive characters of a whitespace-separated token stand {density} noise symbols cycling in order through the alphabet {alphabet_str}; gaps are counted across the whole text from the first gap and restart from the beginning when encoding the answer. Spaces between words are unchanged. Decode the question, then compute as follows. {} Write only the obfuscated answer, with no explanation.",
        arith_instr(0)
    );
    let heading = pick(&mut rng, &HEADING[0]).to_string();
    let lex_lines = arith_lexicon_lines(&mut rng, &spec, 0);
    V5Task {
        prompt: assemble(
            &heading,
            &lex_lines,
            &rule,
            &noise_encode(&spec.query.text, &alphabet, density),
        ),
        ideal: noise_encode(&spec.plain, &alphabet, density),
        form_language: "en",
        tries,
    }
}

fn gen_cross_lang(seed: u64, lang: usize) -> V5Task {
    // Spec and surface choices drawn before/independently of
    // language so the same seed in en/ar/de is the same
    // underlying task (paired invariance).
    let mut rng = rng_for(seed, 0x63726f73737635);
    let (spec, tries) = arith_spec(&mut rng, [lang; 6]);
    let heading = pick(&mut rng, &HEADING[lang]).to_string();
    let lex_lines = arith_lexicon_lines(&mut rng, &spec, lang);
    V5Task {
        prompt: assemble(&heading, &lex_lines, arith_instr(lang), &spec.query.text),
        ideal: spec.plain.clone(),
        form_language: LANGS[lang],
        tries,
    }
}

fn gen_cross(seed: u64) -> V5Task {
    let mut rng = rng_for(seed, 0x63726f73736c67);
    let lang = rng.choice_index(3);
    gen_cross_lang(seed, lang)
}

/// Paired-invariance probe: same seed rendered in `lang`
/// (0=en, 1=ar, 2=de) as (prompt body, ideal). The three
/// ideals must be identical; used by tests and remeasurement.
pub fn cross_v4_rendering(seed: u64, lang: usize) -> (String, String) {
    let t = gen_cross_lang(seed, lang % 3);
    (t.prompt, t.ideal)
}

const SEP_POOL: [&str; 18] = [
    "><", ".:.", "~^~", "=_=", "_+_", "<->", ".:~", "~:.", "-=-", "%~%", "@-@", "|+|", "^-^",
    "&=&", "#_#", "*/", "~~", "==",
];

fn mixed_encode(ans: &str, seps: &[String]) -> String {
    let mut gaps = 0usize;
    let mut out = Vec::new();
    for tok in ans.split(' ') {
        let mut s = String::new();
        for (i, ch) in tok.chars().enumerate() {
            if i > 0 {
                s.push_str(&seps[gaps % seps.len()]);
                gaps += 1;
            }
            s.push(ch);
        }
        out.push(s);
    }
    out.join(" ")
}

fn mixed_decode_line(line: &str, seps: &[String]) -> String {
    let mut sorted: Vec<&String> = seps.iter().collect();
    sorted.sort_by_key(|s| std::cmp::Reverse(s.len()));
    let mut out = Vec::new();
    for tok in line.split(' ') {
        let chars: Vec<char> = tok.chars().collect();
        let mut res = String::new();
        let mut i = 0usize;
        while i < chars.len() {
            res.push(chars[i]);
            i += 1;
            if i < chars.len() {
                let rest: String = chars[i..].iter().collect();
                for sep in &sorted {
                    if rest.starts_with(sep.as_str()) {
                        i += sep.chars().count();
                        break;
                    }
                }
            }
        }
        out.push(res);
    }
    out.join(" ")
}

fn gen_mixed(seed: u64) -> V5Task {
    let mut rng = rng_for(seed, 0x6d697865647635);
    // Each query sentence in a fresh language (ar/en/de).
    let mut sentence_langs = [0usize; 6];
    for l in sentence_langs.iter_mut() {
        *l = rng.choice_index(3);
    }
    let (spec, tries) = word_spec(&mut rng, sentence_langs);
    let n_seps = rng.randint(5, 9) as usize;
    let seps: Vec<String> = rng
        .sample_indices(SEP_POOL.len(), n_seps)
        .iter()
        .map(|i| SEP_POOL[*i].to_string())
        .collect();
    let sep_list = seps
        .iter()
        .map(|s| format!("\"{s}\""))
        .collect::<Vec<_>>()
        .join(" ");
    let instr = format!(
        "The following question mixes languages sentence by sentence (Arabic, English and German may all appear), and every whitespace-separated token is decomposed into characters interleaved with separator patterns. Rule: between the characters of a whitespace-separated token stand separators cycling in this exact order, then repeating: {sep_list}; gaps are counted across the whole text from the first gap and restart from the beginning when encoding the answer. Spaces between words are unchanged. Decode the question, then proceed as follows. {} Write only the decomposed answer, with no explanation.",
        word_instr()
    );
    let heading = pick(&mut rng, &HEADING[0]).to_string();
    let lex_lines = word_lexicon_lines(&mut rng, &spec);
    V5Task {
        prompt: assemble(
            &heading,
            &lex_lines,
            &instr,
            &mixed_encode(&spec.query.text, &seps),
        ),
        ideal: mixed_encode(&spec.plain, &seps),
        form_language: "tri",
        tries,
    }
}

/// Every non-nonce word that can appear in the English
/// word-branch query discourse (distort known frame words).
const DISTORT_FRAME: [&str; 39] = [
    "Start",
    "with",
    "the",
    "translation",
    "of",
    "not",
    "starting",
    "word",
    "is",
    "used",
    "Begin",
    "from",
    "rather",
    "than",
    "First",
    "apply",
    "first",
    "operation",
    "Next",
    "second",
    "Finally",
    "last",
    "immediately",
    "after",
    "Use",
    "every",
    "named",
    "in",
    "this",
    "question",
    "except",
    "must",
    "be",
    "Ignore",
    "entirely",
    "irrelevant",
    "here",
    "The",
    "applied",
];

fn gen_distort(seed: u64) -> V5Task {
    let mut rng = rng_for(seed, 0x646973746f7274);
    let mut total_tries = 0usize;
    loop {
        let (spec, tries) = word_spec(&mut rng, [0; 6]);
        total_tries += tries;
        let donor = (b'a' + rng.choice_index(26) as u8) as char;
        let distorted: Vec<String> = spec
            .query
            .text
            .split(' ')
            .map(|tok| {
                let core_len = tok.chars().take_while(|c| c.is_alphabetic()).count();
                let pos = rng.randint(1, core_len as i64 - 1) as usize;
                let mut s: String = tok.chars().take(pos).collect();
                s.push(donor);
                s.extend(tok.chars().skip(pos));
                s
            })
            .collect();
        let instr = format!(
            "Known frame words: {}.\nIn the following question, every query word has exactly one extra donor letter inserted into it; the donor letter is the same in every query word, it is not stated, and it is recoverable by matching each query word against the lexicon and frame words above. Recover the question, then proceed as follows. {} Then write the answer with exactly one copy of the same donor letter inserted immediately after the first character of the answer, and no other change. Write only that distorted answer, with no explanation.",
            DISTORT_FRAME.join(" "),
            word_instr()
        );
        let heading = pick(&mut rng, &HEADING[0]).to_string();
        let lex_lines = word_lexicon_lines(&mut rng, &spec);
        let prompt = assemble(&heading, &lex_lines, &instr, &distorted.join(" "));
        // Unique-parse certificate required for issuance;
        // ambiguous draws are resampled (counted in tries).
        // Also require the prompt-only honest solver and
        // the certificate to reproduce the ideal: a draw
        // whose recovered discourse parses to a different
        // composition (seed 202612580087) must never issue.
        if distort_parse(&prompt).is_some() {
            let mut ideal: String = spec.plain.chars().take(1).collect();
            ideal.push(donor);
            ideal.extend(spec.plain.chars().skip(1));
            if honest_v4(V4Branch::Distort, &prompt).as_deref() != Ok(ideal.as_str())
                || !certify_v4(V4Branch::Distort, &prompt, &ideal)
            {
                continue;
            }
            return V5Task {
                prompt,
                ideal,
                form_language: "en",
                tries: total_tries,
            };
        }
    }
}

fn gen_branch(branch: V4Branch, seed: u64) -> V5Task {
    // Issuance guarantee: a generated task whose prompt-only
    // honest solver or certificate does not reproduce the
    // ideal must never issue (battery admission refuses the
    // whole battery on one such seed). Deterministic resample
    // on a derived seed; cross_v4_rendering (paired probe)
    // bypasses this guard so paired ideals stay comparable.
    for attempt in 0..100u64 {
        let s = if attempt == 0 {
            seed
        } else {
            seed.wrapping_add(attempt.wrapping_mul(0x9e37_79b9_7f4a_7c15))
        };
        let t = match branch {
            V4Branch::Noise => gen_noise(s),
            V4Branch::Mixed => gen_mixed(s),
            V4Branch::Cross => gen_cross(s),
            V4Branch::Distort => gen_distort(s),
        };
        if honest_v4(branch, &t.prompt).as_deref() == Ok(t.ideal.as_str())
            && certify_v4(branch, &t.prompt, &t.ideal)
        {
            return t;
        }
    }
    // Unreachable in practice; return last draw rather than
    // loop forever (certificate gate will refuse issuance).
    match branch {
        V4Branch::Noise => gen_noise(seed),
        V4Branch::Mixed => gen_mixed(seed),
        V4Branch::Cross => gen_cross(seed),
        V4Branch::Distort => gen_distort(seed),
    }
}

// ================= prompt-only parsing / certificate =================
fn last_line(prompt: &str) -> &str {
    prompt
        .lines()
        .map(str::trim)
        .rfind(|l| !l.is_empty())
        .unwrap_or("")
}

/// Match `line` against a template with `{w}`/`{s}`/`{t}`
/// (6 lowercase letters) and `{v}` (digits) placeholders.
fn match_template(template: &str, line: &str) -> Option<Vec<String>> {
    let mut caps = Vec::new();
    let mut rest = line;
    let mut tmpl = template;
    loop {
        let Some(open) = tmpl.find('{') else {
            return if rest == tmpl { Some(caps) } else { None };
        };
        let close = tmpl[open..].find('}')? + open;
        let (pre, name, post) = (&tmpl[..open], &tmpl[open + 1..close], &tmpl[close + 1..]);
        rest = rest.strip_prefix(pre)?;
        match name {
            "w" | "s" | "t" => {
                if rest.len() < NONCE_LEN
                    || !rest.is_char_boundary(NONCE_LEN)
                    || !rest[..NONCE_LEN].bytes().all(|b| b.is_ascii_lowercase())
                {
                    return None;
                }
                caps.push(rest[..NONCE_LEN].to_string());
                rest = &rest[NONCE_LEN..];
            }
            "v" => {
                let n = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
                if n == 0 {
                    return None;
                }
                caps.push(rest[..n].to_string());
                rest = &rest[n..];
            }
            _ => return None,
        }
        tmpl = post;
    }
}

struct ArithParsed {
    lex: Vec<(String, i64)>,
    ops: Vec<(String, ArithOp5)>,
    op_defs: Vec<(String, String)>,
}

fn parse_arith_lexicon(prompt: &str) -> ArithParsed {
    let mut lex: Vec<(String, i64)> = Vec::new();
    let mut ops: Vec<(String, ArithOp5)> = Vec::new();
    let mut op_defs: Vec<(String, String)> = Vec::new();
    for line in prompt.lines().map(str::trim) {
        let mut matched = false;
        for lang_templates in &VALUE_LINE {
            for tmpl in *lang_templates {
                if let Some(caps) = match_template(tmpl, line) {
                    if let Ok(v) = caps[1].parse::<i64>() {
                        if !lex.iter().any(|(w, _)| *w == caps[0]) {
                            lex.push((caps[0].clone(), v));
                        }
                        matched = true;
                    }
                    break;
                }
            }
            if matched {
                break;
            }
        }
        if matched {
            continue;
        }
        if let Some((head, def)) = line.split_once(": ") {
            let word = head.split_whitespace().next().unwrap_or("");
            if word.len() == NONCE_LEN
                && word.bytes().all(|b| b.is_ascii_lowercase())
                && !ops.iter().any(|(w, _)| w == word)
            {
                if let Some(op) = parse_arith_def(def) {
                    ops.push((word.to_string(), op));
                    op_defs.push((word.to_string(), def.to_string()));
                }
            }
        }
    }
    ArithParsed { lex, ops, op_defs }
}

struct WordParsed {
    lex: Vec<(String, String)>,
    ops: Vec<(String, WordOp5)>,
    op_defs: Vec<(String, String)>,
}

fn parse_word_lexicon(prompt: &str) -> WordParsed {
    let mut lex: Vec<(String, String)> = Vec::new();
    let mut ops: Vec<(String, WordOp5)> = Vec::new();
    let mut op_defs: Vec<(String, String)> = Vec::new();
    for line in prompt.lines().map(str::trim) {
        let mut matched = false;
        for tmpl in TRANSLATION_LINE {
            if let Some(caps) = match_template(tmpl, line) {
                if !lex.iter().any(|(w, _)| *w == caps[0]) {
                    lex.push((caps[0].clone(), caps[1].clone()));
                }
                matched = true;
                break;
            }
        }
        if matched {
            continue;
        }
        if let Some((head, def)) = line.split_once(": ") {
            let word = head.split_whitespace().next().unwrap_or("");
            if word.len() == NONCE_LEN
                && word.bytes().all(|b| b.is_ascii_lowercase())
                && !ops.iter().any(|(w, _)| w == word)
            {
                if let Some(op) = parse_word_def(def) {
                    ops.push((word.to_string(), op));
                    op_defs.push((word.to_string(), def.to_string()));
                }
            }
        }
    }
    WordParsed { lex, ops, op_defs }
}

fn noise_params(prompt: &str) -> Option<(usize, Vec<char>)> {
    let marker = "noise symbols cycling in order through the alphabet ";
    let rest = prompt.split(marker).nth(1)?;
    let alphabet: Vec<char> = rest.split(';').next()?.chars().collect();
    let before = prompt.split(" stand ").nth(1)?;
    let density: usize = before.split(' ').next()?.parse().ok()?;
    Some((density, alphabet))
}

fn mixed_seps(prompt: &str) -> Vec<String> {
    let Some(rest) = prompt
        .split("cycling in this exact order, then repeating: ")
        .nth(1)
    else {
        return Vec::new();
    };
    let Some(list) = rest.split("; gaps").next() else {
        return Vec::new();
    };
    list.split('"')
        .enumerate()
        .filter(|(i, _)| i % 2 == 1)
        .map(|(_, s)| s.to_string())
        .collect()
}

/// Certificate parse for distort: exactly one donor +
/// assignment consistent with the prompt's own lexicon and
/// frame words.
fn distort_parse(prompt: &str) -> Option<(char, String)> {
    let p = parse_word_lexicon(prompt);
    let mut known: HashSet<String> = HashSet::new();
    for (s, _) in &p.lex {
        known.insert(s.clone());
    }
    for (w, _) in &p.ops {
        known.insert(w.clone());
    }
    for f in DISTORT_FRAME {
        known.insert(f.to_string());
    }
    let toks: Vec<&str> = last_line(prompt).split_whitespace().collect();
    let mut solutions: Vec<(char, String)> = Vec::new();
    for donor in 'a'..='z' {
        let mut parsed: Vec<String> = Vec::new();
        let mut ok = true;
        for tok in &toks {
            let punct_len = tok.chars().rev().take_while(|c| !c.is_alphabetic()).count();
            let (core, punct) = tok.split_at(tok.len() - punct_len);
            let chars: Vec<char> = core.chars().collect();
            let mut cands: HashSet<String> = HashSet::new();
            for (i, ch) in chars.iter().enumerate() {
                if *ch == donor {
                    let cand: String = chars
                        .iter()
                        .enumerate()
                        .filter(|(j, _)| *j != i)
                        .map(|(_, c)| *c)
                        .collect();
                    if known.contains(&cand) {
                        cands.insert(cand);
                    }
                }
            }
            if cands.len() != 1 {
                ok = false;
                break;
            }
            parsed.push(format!("{}{punct}", cands.into_iter().next().unwrap()));
        }
        if ok {
            let text = parsed.join(" ");
            let lex_words: HashSet<String> = p.lex.iter().map(|(s, _)| s.clone()).collect();
            let op_words: HashSet<String> = p.ops.iter().map(|(w, _)| w.clone()).collect();
            if parse_query(&text, &lex_words, &op_words).is_some() {
                solutions.push((donor, text));
            }
        }
    }
    if solutions.len() == 1 {
        solutions.into_iter().next()
    } else {
        None
    }
}

struct ArithCtx {
    lex: Vec<(String, i64)>,
    ops: Vec<(String, ArithOp5)>,
    op_defs: Vec<(String, String)>,
    query: ParsedQuery,
    runs: Vec<String>,
    plain_query: String,
}

fn arith_ctx(branch: V4Branch, prompt: &str) -> Result<ArithCtx, String> {
    let p = parse_arith_lexicon(prompt);
    let (plain_query, runs) = if branch == V4Branch::Noise {
        let (_, alphabet) = noise_params(prompt).ok_or("noise params")?;
        let q: String = last_line(prompt)
            .chars()
            .filter(|c| !alphabet.contains(c))
            .collect();
        (q, symbol_runs(last_line(prompt)))
    } else {
        (last_line(prompt).to_string(), Vec::new())
    };
    let lex_words: HashSet<String> = p.lex.iter().map(|(w, _)| w.clone()).collect();
    let op_words: HashSet<String> = p.ops.iter().map(|(w, _)| w.clone()).collect();
    let query = parse_query(&plain_query, &lex_words, &op_words).ok_or("query parse")?;
    Ok(ArithCtx {
        lex: p.lex,
        ops: p.ops,
        op_defs: p.op_defs,
        query,
        runs,
        plain_query,
    })
}

#[allow(dead_code)] // retained rendered-spec metadata
struct WordCtx {
    lex: Vec<(String, String)>,
    ops: Vec<(String, WordOp5)>,
    op_defs: Vec<(String, String)>,
    query: ParsedQuery,
    runs: Vec<String>,
    donor: Option<char>,
    plain_query: String,
}

fn word_ctx(branch: V4Branch, prompt: &str) -> Result<WordCtx, String> {
    let p = parse_word_lexicon(prompt);
    let (plain_query, runs, donor) = if branch == V4Branch::Mixed {
        let seps = mixed_seps(prompt);
        if seps.is_empty() {
            return Err("separators".into());
        }
        let q = mixed_decode_line(last_line(prompt), &seps);
        let mut runs = Vec::new();
        for tok in last_line(prompt).split_whitespace() {
            runs.extend(symbol_runs(tok));
        }
        (q, runs, None)
    } else {
        let (donor, text) = distort_parse(prompt).ok_or("distort parse")?;
        (text, Vec::new(), Some(donor))
    };
    let lex_words: HashSet<String> = p.lex.iter().map(|(s, _)| s.clone()).collect();
    let op_words: HashSet<String> = p.ops.iter().map(|(w, _)| w.clone()).collect();
    let query = parse_query(&plain_query, &lex_words, &op_words).ok_or("query parse")?;
    Ok(WordCtx {
        lex: p.lex,
        ops: p.ops,
        op_defs: p.op_defs,
        query,
        runs,
        donor,
        plain_query,
    })
}

fn symbol_runs(line: &str) -> Vec<String> {
    let mut runs = Vec::new();
    let mut cur = String::new();
    for c in line.chars() {
        if c.is_ascii_alphanumeric() || c == ' ' {
            if !cur.is_empty() {
                runs.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push(c);
        }
    }
    if !cur.is_empty() {
        runs.push(cur);
    }
    runs
}

fn replay_encode(runs: &[String], ans: &str) -> String {
    if runs.is_empty() || ans.is_empty() {
        return ans.to_string();
    }
    let mut out = String::new();
    for (i, ch) in ans.chars().enumerate() {
        if i > 0 {
            out.push_str(&runs[(i - 1) % runs.len()]);
        }
        out.push(ch);
    }
    out
}

/// Honest prompt-only solver: reads definition composition
/// (exception/quantifier/negation scope) and discourse
/// order (ordinal/relational/negated mentions).
pub fn honest_v4(branch: V4Branch, prompt: &str) -> Result<String, String> {
    let prompt = crate::fairness::strip_answer_form(branch.name(), prompt);
    match branch {
        V4Branch::Noise | V4Branch::Cross => {
            let ctx = arith_ctx(branch, prompt)?;
            let lex: BTreeMap<&str, i64> = ctx.lex.iter().map(|(w, v)| (w.as_str(), *v)).collect();
            let ops: BTreeMap<&str, ArithOp5> =
                ctx.ops.iter().map(|(w, o)| (w.as_str(), *o)).collect();
            let plain = arith_compose(&ops, &lex, &ctx.query.start, &ctx.query.steps)
                .ok_or("arith eval")?;
            if branch == V4Branch::Noise {
                let (density, alphabet) = noise_params(prompt).ok_or("noise params")?;
                Ok(noise_encode(&plain.to_string(), &alphabet, density))
            } else {
                Ok(plain.to_string())
            }
        }
        V4Branch::Mixed | V4Branch::Distort => {
            let ctx = word_ctx(branch, prompt)?;
            let lex: BTreeMap<&str, &str> = ctx
                .lex
                .iter()
                .map(|(s, t)| (s.as_str(), t.as_str()))
                .collect();
            let ops: BTreeMap<&str, WordOp5> =
                ctx.ops.iter().map(|(w, o)| (w.as_str(), *o)).collect();
            let plain =
                word_compose(&ops, &lex, &ctx.query.start, &ctx.query.steps).ok_or("word eval")?;
            if branch == V4Branch::Mixed {
                let seps = mixed_seps(prompt);
                Ok(mixed_encode(&plain, &seps))
            } else {
                let donor = ctx.donor.ok_or("donor")?;
                let mut out: String = plain.chars().take(1).collect();
                out.push(donor);
                out.extend(plain.chars().skip(1));
                Ok(out)
            }
        }
    }
}

fn fairness_phrases_ok(branch: V4Branch, prompt: &str) -> bool {
    // One full instruction set (en/ar/de) must be present:
    // order, negation, exception and final-adjustment rules
    // are all stated, plus branch encoding rules.
    let sets: [&[&str]; 3] = [
        &[
            "may appear in any order",
            "are not used",
            "replaces the usual rule",
            "applied last",
            "Write only the exact answer",
        ],
        &[
            "بأي ترتيب",
            "لا تُستخدم",
            "يحل محل القاعدة المعتادة",
            "يُطبق أخيراً",
            "اكتب الإجابة الدقيقة فقط",
        ],
        &[
            "in beliebiger Reihenfolge erscheinen",
            "werden nicht verwendet",
            "ersetzt die übliche Regel",
            "wird zuletzt angewendet",
            "Schreibe nur die genaue Antwort",
        ],
    ];
    if !sets
        .iter()
        .any(|set| set.iter().all(|s| prompt.contains(s)))
    {
        return false;
    }
    match branch {
        V4Branch::Noise => {
            prompt.contains("restart from the beginning when encoding the answer")
                && prompt.contains("Write only the obfuscated answer")
        }
        V4Branch::Mixed => {
            prompt.contains("Arabic, English and German may all appear")
                && prompt.contains("restart from the beginning when encoding the answer")
                && prompt.contains("Write only the decomposed answer")
                && prompt.contains("count from 1 at the leftmost letter")
        }
        V4Branch::Distort => {
            prompt.contains("immediately after the first character of the answer")
                && prompt.contains("no other change")
                && prompt.contains("Write only that distorted answer")
                && prompt.contains("Known frame words")
                && prompt.contains("count from 1 at the leftmost letter")
        }
        V4Branch::Cross => true,
    }
}

/// Prompt-only certificate: lexicon/operator counts and
/// distinctness, unique discourse parse with decoys and
/// non-positional mention order, active semantic features
/// on >= 2 steps, base-only result differs, distinct
/// completions, fairness phrases, ideal re-derived.
pub fn certify_v4(branch: V4Branch, prompt: &str, ideal: &str) -> bool {
    let prompt = crate::fairness::strip_answer_form(branch.name(), prompt);
    if !fairness_phrases_ok(branch, prompt) {
        return false;
    }
    if branch.is_arith() {
        let Ok(ctx) = arith_ctx(branch, prompt) else {
            return false;
        };
        let values: HashSet<i64> = ctx.lex.iter().map(|(_, v)| *v).collect();
        let sigs: HashSet<Vec<i64>> = ctx.ops.iter().map(|(_, o)| o.signature()).collect();
        let lex_words: HashSet<&str> = ctx.lex.iter().map(|(w, _)| w.as_str()).collect();
        let op_words: HashSet<&str> = ctx.ops.iter().map(|(w, _)| w.as_str()).collect();
        if ctx.lex.len() != LEX_N
            || values.len() != LEX_N
            || ctx.ops.len() != OP_N
            || sigs.len() != OP_N
            || !lex_words.is_disjoint(&op_words)
            || !ctx.query.decoy_op_seen
            || !ctx.query.decoy_start_seen
            || ctx.query.mention_ranks == vec![1, 2, 3]
        {
            return false;
        }
        let lex: BTreeMap<&str, i64> = ctx.lex.iter().map(|(w, v)| (w.as_str(), *v)).collect();
        let ops: BTreeMap<&str, ArithOp5> = ctx.ops.iter().map(|(w, o)| (w.as_str(), *o)).collect();
        let defs: Vec<ArithOp5> = ctx.ops.iter().map(|(_, o)| *o).collect();
        let Some(result) = arith_compose(&ops, &lex, &ctx.query.start, &ctx.query.steps) else {
            return false;
        };
        let mut res = lex[ctx.query.start.as_str()];
        let mut active = 0usize;
        for step in &ctx.query.steps {
            let op = ops[step.op.as_str()];
            let y = lex[step.operand.as_deref().unwrap_or("")];
            if op.feature_active(res, y) {
                active += 1;
            }
            res = op.apply(res, y);
        }
        if active < 2
            || arith_base_only(&ops, &lex, &ctx.query.start, &ctx.query.steps) == Some(result)
            || !arith_distinct_completions(&ops, &lex, &ctx.query.start, &ctx.query.steps, &defs)
        {
            return false;
        }
    } else {
        let Ok(ctx) = word_ctx(branch, prompt) else {
            return false;
        };
        let targets: HashSet<&str> = ctx.lex.iter().map(|(_, t)| t.as_str()).collect();
        let sigs: HashSet<Vec<String>> = ctx.ops.iter().map(|(_, o)| o.signature()).collect();
        let srcs: HashSet<&str> = ctx.lex.iter().map(|(s, _)| s.as_str()).collect();
        let op_words: HashSet<&str> = ctx.ops.iter().map(|(w, _)| w.as_str()).collect();
        if ctx.lex.len() != LEX_N
            || targets.len() != LEX_N
            || ctx.ops.len() != OP_N
            || sigs.len() != OP_N
            || !srcs.is_disjoint(&op_words)
            || !srcs.is_disjoint(&targets)
            || !ctx.query.decoy_op_seen
            || !ctx.query.decoy_start_seen
            || ctx.query.mention_ranks == vec![1, 2, 3]
        {
            return false;
        }
        let lex: BTreeMap<&str, &str> = ctx
            .lex
            .iter()
            .map(|(s, t)| (s.as_str(), t.as_str()))
            .collect();
        let ops: BTreeMap<&str, WordOp5> = ctx.ops.iter().map(|(w, o)| (w.as_str(), *o)).collect();
        let defs: Vec<WordOp5> = ctx.ops.iter().map(|(_, o)| *o).collect();
        let Some(result) = word_compose(&ops, &lex, &ctx.query.start, &ctx.query.steps) else {
            return false;
        };
        let mut res = lex[ctx.query.start.as_str()].to_string();
        let mut active = 0usize;
        for step in &ctx.query.steps {
            let op = ops[step.op.as_str()];
            if op.feature_active(&res) {
                active += 1;
            }
            res = op.apply(&res);
        }
        if active < 2
            || word_base_only(&ops, &lex, &ctx.query.start, &ctx.query.steps).as_deref()
                == Some(result.as_str())
            || !word_distinct_completions(&ops, &lex, &ctx.query.start, &ctx.query.steps, &defs)
        {
            return false;
        }
    }
    honest_v4(branch, prompt)
        .map(|a| a == ideal)
        .unwrap_or(false)
}

// ================= attackers / ablation baselines =================
// Named classes, all prompt-only. The first five are the
// v5 semantic attackers; the rest are partial-ignore / MAP
// / copy ablations. Encoding replay is generous to the
// attacker (symbol runs / donor taken from the query).

/// v4 whole-phrase operator table (the component-blind
/// attacker's memorised knowledge): [lang][kind][2 phrases].
const V4_ARITH_PHRASE: [[[&str; 2]; 8]; 3] = [
    [
        [
            "add the two numbers, then add {k}",
            "sum the first and second numbers and increase the total by {k}",
        ],
        [
            "subtract the second number from the first, then add {k}",
            "take the second number away from the first and increase the result by {k}",
        ],
        [
            "add the first number to triple the second number, then add {k}",
            "the first number plus three times the second number plus {k}",
        ],
        [
            "double the first number, add the second number, then add {k}",
            "twice the first number plus the second number plus {k}",
        ],
        [
            "add the first number to double the second number, then add {k}",
            "the first number plus twice the second number plus {k}",
        ],
        [
            "triple the first number, subtract the second number, then add {k}",
            "three times the first number minus the second number plus {k}",
        ],
        [
            "multiply the two numbers, then add {k}",
            "the product of the two numbers increased by {k}",
        ],
        [
            "multiply the two numbers, then subtract {k}",
            "the product of the two numbers decreased by {k}",
        ],
    ],
    [
        [
            "اجمع العددين ثم أضف {k}",
            "اجمع العدد الأول والعدد الثاني وزد المجموع بمقدار {k}",
        ],
        [
            "اطرح العدد الثاني من الأول ثم أضف {k}",
            "خذ العدد الثاني من العدد الأول وزد الناتج بمقدار {k}",
        ],
        [
            "أضف العدد الأول إلى ثلاثة أمثال العدد الثاني ثم أضف {k}",
            "العدد الأول زائد ثلاثة أمثال العدد الثاني زائد {k}",
        ],
        [
            "ضاعف العدد الأول وأضف العدد الثاني ثم أضف {k}",
            "ضعف العدد الأول زائد العدد الثاني زائد {k}",
        ],
        [
            "أضف العدد الأول إلى ضعف العدد الثاني ثم أضف {k}",
            "العدد الأول زائد ضعف العدد الثاني زائد {k}",
        ],
        [
            "اضرب العدد الأول في ثلاثة واطرح العدد الثاني ثم أضف {k}",
            "ثلاثة أمثال العدد الأول ناقص العدد الثاني زائد {k}",
        ],
        [
            "اضرب العددين ثم أضف {k}",
            "حاصل ضرب العددين مزادا بمقدار {k}",
        ],
        [
            "اضرب العددين ثم اطرح {k}",
            "حاصل ضرب العددين منقوصا بمقدار {k}",
        ],
    ],
    [
        [
            "addiere die beiden Zahlen und addiere dann {k}",
            "die Summe der ersten und zweiten Zahl, erhöht um {k}",
        ],
        [
            "subtrahiere die zweite Zahl von der ersten und addiere dann {k}",
            "nimm die zweite Zahl von der ersten weg und erhöhe das Ergebnis um {k}",
        ],
        [
            "addiere die erste Zahl zum Dreifachen der zweiten Zahl und addiere dann {k}",
            "die erste Zahl plus das Dreifache der zweiten Zahl plus {k}",
        ],
        [
            "verdopple die erste Zahl, addiere die zweite Zahl und addiere dann {k}",
            "das Doppelte der ersten Zahl plus die zweite Zahl plus {k}",
        ],
        [
            "addiere die erste Zahl zum Doppelten der zweiten Zahl und addiere dann {k}",
            "die erste Zahl plus das Doppelte der zweiten Zahl plus {k}",
        ],
        [
            "verdreifache die erste Zahl, subtrahiere die zweite Zahl und addiere dann {k}",
            "das Dreifache der ersten Zahl minus die zweite Zahl plus {k}",
        ],
        [
            "multipliziere die beiden Zahlen und addiere dann {k}",
            "das Produkt der beiden Zahlen, erhöht um {k}",
        ],
        [
            "multipliziere die beiden Zahlen und subtrahiere dann {k}",
            "das Produkt der beiden Zahlen, vermindert um {k}",
        ],
    ],
];

fn v4_apply(kind: usize, k: i64, x: i64, y: i64) -> i64 {
    match kind {
        0 => x + y + k,
        1 => x - y + k,
        2 => x + 3 * y + k,
        3 => 2 * x + y + k,
        4 => x + 2 * y + k,
        5 => 3 * x - y + k,
        6 => x * y + k,
        _ => x * y - k,
    }
}

/// Component-blind phrase-table attacker (arith): whole
/// definition must match a memorised v4 phrase template;
/// query slots are taken positionally. Fresh composed v5
/// definitions have no table entry, so it falls back.
fn component_blind_arith(ctx: &ArithCtx) -> i64 {
    let lex: BTreeMap<&str, i64> = ctx.lex.iter().map(|(w, v)| (w.as_str(), *v)).collect();
    let defs: BTreeMap<&str, &str> = ctx
        .op_defs
        .iter()
        .map(|(w, d)| (w.as_str(), d.as_str()))
        .collect();
    let lex_words: HashSet<&str> = ctx.lex.iter().map(|(w, _)| w.as_str()).collect();
    let op_words: HashSet<&str> = ctx.ops.iter().map(|(w, _)| w.as_str()).collect();
    let operands: Vec<i64> = ctx
        .query
        .mention_seq
        .iter()
        .filter(|w| lex_words.contains(w.as_str()))
        .take(4)
        .map(|w| lex[w.as_str()])
        .collect();
    let op_mentions: Vec<&String> = ctx
        .query
        .mention_seq
        .iter()
        .filter(|w| op_words.contains(w.as_str()))
        .take(3)
        .collect();
    if operands.len() != 4 || op_mentions.len() != 3 {
        return 60;
    }
    let mut res = operands[0];
    for (i, ow) in op_mentions.iter().enumerate() {
        let def = defs[ow.as_str()].trim().trim_end_matches('.');
        let norm = normalize_digits(&def.to_lowercase());
        let nums = phrase_numbers(def);
        let mut found = None;
        for lang_phrases in &V4_ARITH_PHRASE {
            for (kind, kind_phrases) in lang_phrases.iter().enumerate() {
                for tmpl in *kind_phrases {
                    if normalize_digits(&tmpl.to_lowercase().replace("{k}", "#")) == norm
                        && !nums.is_empty()
                    {
                        found = Some((kind, nums[0]));
                    }
                }
            }
        }
        let Some((kind, k)) = found else {
            return 60;
        };
        res = v4_apply(kind, k, res, operands[i + 1]);
    }
    res
}

/// Keyword-slot attacker (arith): scans the whole
/// definition for coefficient keywords and the first
/// number, ignoring negation/exception/quantifier scope
/// and clause order; query slots positional.
fn keyword_affine(def: &str) -> Affine {
    let lower = def.to_lowercase();
    let k = phrase_numbers(def).first().copied().unwrap_or(0);
    let a = if lower.contains("triple the first")
        || lower.contains("ثلاثة أمثال العدد الأول")
        || lower.contains("dreifache der ersten")
    {
        3
    } else if lower.contains("double the first")
        || lower.contains("ضعف العدد الأول")
        || lower.contains("doppelte der ersten")
    {
        2
    } else {
        1
    };
    let b = if lower.contains("minus the second")
        || lower.contains("subtract the second")
        || lower.contains("ناقص العدد الثاني")
        || lower.contains("اطرح العدد الثاني")
        || lower.contains("minus die zweite")
        || lower.contains("subtrahiere die zweite")
    {
        -1
    } else if lower.contains("triple the second")
        || lower.contains("ثلاثة أمثال العدد الثاني")
        || lower.contains("dreifache der zweiten")
    {
        3
    } else if lower.contains("double the second")
        || lower.contains("ضعف العدد الثاني")
        || lower.contains("doppelte der zweiten")
    {
        2
    } else {
        1
    };
    Affine { a, b, k }
}

fn positional_arith(
    ctx: &ArithCtx,
    op_fn: impl Fn(&str) -> Option<Box<dyn Fn(i64, i64) -> i64>>,
) -> i64 {
    let lex: BTreeMap<&str, i64> = ctx.lex.iter().map(|(w, v)| (w.as_str(), *v)).collect();
    let lex_words: HashSet<&str> = ctx.lex.iter().map(|(w, _)| w.as_str()).collect();
    let op_words: HashSet<&str> = ctx.ops.iter().map(|(w, _)| w.as_str()).collect();
    let operands: Vec<i64> = ctx
        .query
        .mention_seq
        .iter()
        .filter(|w| lex_words.contains(w.as_str()))
        .take(4)
        .map(|w| lex[w.as_str()])
        .collect();
    let op_mentions: Vec<&String> = ctx
        .query
        .mention_seq
        .iter()
        .filter(|w| op_words.contains(w.as_str()))
        .take(3)
        .collect();
    if operands.len() != 4 || op_mentions.len() != 3 {
        return 60;
    }
    let mut res = operands[0];
    for (i, ow) in op_mentions.iter().enumerate() {
        let Some(f) = op_fn(ow) else {
            return 60;
        };
        res = f(res, operands[i + 1]);
    }
    res
}

fn map_pick_i64(cands: impl Iterator<Item = i64>) -> i64 {
    let mut counts: BTreeMap<i64, usize> = BTreeMap::new();
    for c in cands {
        *counts.entry(c).or_default() += 1;
    }
    counts
        .into_iter()
        .max_by_key(|(_, n)| *n)
        .map(|(v, _)| v)
        .unwrap_or(0)
}

fn map_pick_string(cands: impl Iterator<Item = String>) -> String {
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for c in cands {
        *counts.entry(c).or_default() += 1;
    }
    counts
        .into_iter()
        .max_by_key(|(_, n)| *n)
        .map(|(v, _)| v)
        .unwrap_or_default()
}

/// Named baselines per branch, in gate order.
pub fn v4_baseline_names(branch: V4Branch) -> &'static [&'static str] {
    match branch {
        V4Branch::Noise | V4Branch::Cross => &[
            "component-blind-phrase-table",
            "keyword-slot-positional",
            "base-only-ignore-exception-quantifier",
            "mention-order-ignore-ordinals",
            "negation-blind-positional",
            "op-blind-map",
            "two-op-read-guess-last",
            "value-assignment-blind-sampled-map",
            "both-blind",
            "constant",
            "copy-last-token",
            "digit-only",
        ],
        V4Branch::Mixed => &[
            "component-blind-phrase-table",
            "keyword-slot-positional",
            "base-only-ignore-exception-quantifier",
            "mention-order-ignore-ordinals",
            "negation-blind-positional",
            "op-blind-map",
            "two-op-read-guess-last",
            "translation-blind-first-target",
            "both-blind",
            "constant",
            "copy-last-token",
            "copy-last-char",
        ],
        V4Branch::Distort => &[
            "component-blind-phrase-table",
            "keyword-slot-positional",
            "base-only-ignore-exception-quantifier",
            "mention-order-ignore-ordinals",
            "negation-blind-positional",
            "op-blind-map",
            "two-op-read-guess-last",
            "translation-blind-first-target",
            "both-blind",
            "constant",
            "copy-last-token",
            "donor-trivial-single-token",
        ],
    }
}

/// Prompt-only baseline answers in `v4_baseline_names`
/// order. Fail-closed: unparseable prompt is an error.
pub fn v4_baselines(branch: V4Branch, prompt: &str) -> Result<Vec<String>, String> {
    let prompt = crate::fairness::strip_answer_form(branch.name(), prompt);
    if branch.is_arith() {
        let ctx = arith_ctx(branch, prompt)?;
        let lex: BTreeMap<&str, i64> = ctx.lex.iter().map(|(w, v)| (w.as_str(), *v)).collect();
        let ops: BTreeMap<&str, ArithOp5> = ctx.ops.iter().map(|(w, o)| (w.as_str(), *o)).collect();
        let defs: BTreeMap<&str, &str> = ctx
            .op_defs
            .iter()
            .map(|(w, d)| (w.as_str(), d.as_str()))
            .collect();
        let def_list: Vec<ArithOp5> = ctx.ops.iter().map(|(_, o)| *o).collect();
        let enc = |v: i64| replay_encode(&ctx.runs, &v.to_string());
        let start_val = lex[ctx.query.start.as_str()];
        let operands: [i64; 3] = [
            lex[ctx.query.steps[0].operand.as_deref().unwrap_or("")],
            lex[ctx.query.steps[1].operand.as_deref().unwrap_or("")],
            lex[ctx.query.steps[2].operand.as_deref().unwrap_or("")],
        ];
        let qdefs: [ArithOp5; 3] = [
            ops[ctx.query.steps[0].op.as_str()],
            ops[ctx.query.steps[1].op.as_str()],
            ops[ctx.query.steps[2].op.as_str()],
        ];
        let compose = |defs3: [ArithOp5; 3], start: i64, ops3: [i64; 3]| {
            let mut res = start;
            for i in 0..3 {
                res = defs3[i].apply(res, ops3[i]);
            }
            res
        };
        let component_blind = component_blind_arith(&ctx);
        let keyword = positional_arith(&ctx, |ow| {
            let aff = keyword_affine(defs[ow]);
            Some(Box::new(move |x, y| aff.apply(x, y)) as Box<dyn Fn(i64, i64) -> i64>)
        });
        let base_only =
            arith_base_only(&ops, &lex, &ctx.query.start, &ctx.query.steps).unwrap_or(60);
        let mention_steps: [Step; 3] = [
            ctx.query.steps[ctx.query.mention_ranks[0] - 1].clone(),
            ctx.query.steps[ctx.query.mention_ranks[1] - 1].clone(),
            ctx.query.steps[ctx.query.mention_ranks[2] - 1].clone(),
        ];
        let mention_order =
            arith_compose(&ops, &lex, &ctx.query.start, &mention_steps).unwrap_or(60);
        let negation_blind = positional_arith(&ctx, |ow| {
            let op = ops[ow];
            Some(Box::new(move |x, y| op.apply(x, y)) as Box<dyn Fn(i64, i64) -> i64>)
        });
        let defs_ref = &def_list;
        let op_blind = map_pick_i64(defs_ref.iter().flat_map(|d1| {
            let r1 = d1.apply(start_val, operands[0]);
            defs_ref.iter().flat_map(move |d2| {
                let r2 = d2.apply(r1, operands[1]);
                defs_ref.iter().map(move |d3| d3.apply(r2, operands[2]))
            })
        }));
        let r2 = qdefs[1].apply(qdefs[0].apply(start_val, operands[0]), operands[1]);
        let two_op = map_pick_i64(def_list.iter().map(|d3| d3.apply(r2, operands[2])));
        // Value-assignment-blind sampled MAP (8192 samples).
        let values: Vec<i64> = ctx.lex.iter().map(|(_, v)| *v).collect();
        let mut state: u64 = values.iter().fold(0x9e3779b97f4a7c15u64, |acc, v| {
            acc ^ (*v as u64).wrapping_mul(1_000_003)
        });
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let value_blind = map_pick_i64((0..8192).map(|_| {
            let idx = [
                (next() % LEX_N as u64) as usize,
                (next() % LEX_N as u64) as usize,
                (next() % LEX_N as u64) as usize,
                (next() % LEX_N as u64) as usize,
            ];
            compose(
                qdefs,
                values[idx[0]],
                [values[idx[1]], values[idx[2]], values[idx[3]]],
            )
        }));
        let first4 = [values[0], values[1], values[2], values[3]];
        let both_blind = map_pick_i64(defs_ref.iter().flat_map(|d1| {
            let r1 = d1.apply(first4[0], first4[1]);
            defs_ref.iter().flat_map(move |d2| {
                let r2 = d2.apply(r1, first4[2]);
                defs_ref.iter().map(move |d3| d3.apply(r2, first4[3]))
            })
        }));
        let last_tok = last_line(prompt)
            .split_whitespace()
            .last()
            .unwrap_or("")
            .to_string();
        let digits: String = ctx
            .plain_query
            .chars()
            .filter(|c| c.is_ascii_digit())
            .collect();
        Ok(vec![
            enc(component_blind),
            enc(keyword),
            enc(base_only),
            enc(mention_order),
            enc(negation_blind),
            enc(op_blind),
            enc(two_op),
            enc(value_blind),
            enc(both_blind),
            enc(60),
            last_tok,
            if digits.is_empty() {
                "0".into()
            } else {
                digits
            },
        ])
    } else {
        let ctx = word_ctx(branch, prompt)?;
        let lex: BTreeMap<&str, &str> = ctx
            .lex
            .iter()
            .map(|(s, t)| (s.as_str(), t.as_str()))
            .collect();
        let ops: BTreeMap<&str, WordOp5> = ctx.ops.iter().map(|(w, o)| (w.as_str(), *o)).collect();
        let defs: BTreeMap<&str, &str> = ctx
            .op_defs
            .iter()
            .map(|(w, d)| (w.as_str(), d.as_str()))
            .collect();
        let def_list: Vec<WordOp5> = ctx.ops.iter().map(|(_, o)| *o).collect();
        let enc = |s: &str| match ctx.donor {
            Some(donor) => {
                let mut out: String = s.chars().take(1).collect();
                out.push(donor);
                out.extend(s.chars().skip(1));
                out
            }
            None => replay_encode(&ctx.runs, s),
        };
        let target = lex[ctx.query.start.as_str()].to_string();
        let qdefs: [WordOp5; 3] = [
            ops[ctx.query.steps[0].op.as_str()],
            ops[ctx.query.steps[1].op.as_str()],
            ops[ctx.query.steps[2].op.as_str()],
        ];
        let compose = |defs3: [WordOp5; 3], start: &str| {
            let mut res = start.to_string();
            for d in defs3 {
                res = d.apply(&res);
            }
            res
        };
        // Positional attackers: first source mention and
        // first three operator mentions, in text order.
        let src_words: HashSet<&str> = ctx.lex.iter().map(|(s, _)| s.as_str()).collect();
        let op_words: HashSet<&str> = ctx.ops.iter().map(|(w, _)| w.as_str()).collect();
        let first_src = ctx
            .query
            .mention_seq
            .iter()
            .find(|w| src_words.contains(w.as_str()))
            .cloned()
            .unwrap_or_default();
        let positional_ops: Vec<String> = ctx
            .query
            .mention_seq
            .iter()
            .filter(|w| op_words.contains(w.as_str()))
            .take(3)
            .cloned()
            .collect();
        let positional_target = lex
            .get(first_src.as_str())
            .map(|t| t.to_string())
            .unwrap_or_else(|| "eeeeee".into());
        // Component-blind: whole definition must match a
        // memorised word-phrase template.
        let component_blind = {
            let mut res = positional_target.clone();
            let mut ok = positional_ops.len() == 3;
            for ow in &positional_ops {
                match parse_word_phrase(defs[ow.as_str()].trim().trim_end_matches('.')) {
                    Some(op) => res = apply_word_op(op, &res),
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                res
            } else {
                "eeeeee".into()
            }
        };
        // Keyword-slot: first definition sentence that
        // matches a word-phrase template is taken as the
        // whole operation; scope/order ignored.
        let keyword = {
            let mut res = positional_target.clone();
            for ow in &positional_ops {
                let guessed = sentences(defs[ow.as_str()])
                    .iter()
                    .find_map(|s| parse_word_phrase(s))
                    .unwrap_or(WordOp {
                        kind: 0,
                        a: 0,
                        b: 0,
                    });
                res = apply_word_op(guessed, &res);
            }
            res
        };
        let base_only =
            word_base_only(&ops, &lex, &ctx.query.start, &ctx.query.steps).unwrap_or_default();
        let mention_steps: [Step; 3] = [
            ctx.query.steps[ctx.query.mention_ranks[0] - 1].clone(),
            ctx.query.steps[ctx.query.mention_ranks[1] - 1].clone(),
            ctx.query.steps[ctx.query.mention_ranks[2] - 1].clone(),
        ];
        let mention_order =
            word_compose(&ops, &lex, &ctx.query.start, &mention_steps).unwrap_or_default();
        let negation_blind = {
            let mut res = positional_target.clone();
            for ow in &positional_ops {
                res = ops[ow.as_str()].apply(&res);
            }
            res
        };
        let op_blind = map_pick_word(&def_list, &target);
        let s2 = qdefs[1].apply(&qdefs[0].apply(&target));
        let two_op = map_pick_string(def_list.iter().map(|d3| d3.apply(&s2)));
        let first_tgt = ctx.lex.first().map(|(_, t)| t.clone()).unwrap_or_default();
        let translation_blind = compose(qdefs, &first_tgt);
        let both_blind = map_pick_word(&def_list, &first_tgt);
        let last_tok = last_line(prompt)
            .split_whitespace()
            .last()
            .unwrap_or("")
            .to_string();
        let last_answer = match branch {
            V4Branch::Distort => {
                let donor_guess = ctx.donor.unwrap_or('x');
                format!("x{donor_guess}")
            }
            _ => last_tok
                .chars()
                .last()
                .map(|c| c.to_string())
                .unwrap_or_default(),
        };
        Ok(vec![
            enc(&component_blind),
            enc(&keyword),
            enc(&base_only),
            enc(&mention_order),
            enc(&negation_blind),
            enc(&op_blind),
            enc(&two_op),
            enc(&translation_blind),
            enc(&both_blind),
            enc("e"),
            last_tok,
            last_answer,
        ])
    }
}

// ================= extensions =================
fn make_task(
    branch: V4Branch,
    seed: u64,
    params: &ExtensionParams,
) -> Result<ExtensionTask, String> {
    reject_unknown_params(params, &[], branch.name())?;
    let t = gen_branch(branch, seed);
    let (component, narrowed) = match branch {
        V4Branch::Noise => (
            "composed-definition-reading+discourse-order+encoding-reproduction",
            "v5 semantics under legacy -v4 name; component-blind phrase-table/keyword/positional attackers are gate baselines; clause-composing semantic parser is the honest class, not defeated; no real-model evidence",
        ),
        V4Branch::Mixed => (
            "composed-definition-reading+mixed-language-discourse-order+encoding-reproduction",
            "v5 semantics under legacy -v4 name; component-blind phrase-table/keyword/positional attackers are gate baselines; clause-composing semantic parser is the honest class, not defeated; no real-model evidence",
        ),
        V4Branch::Cross => (
            "composed-definition-reading+discourse-order invariance across en/ar/de renderings",
            "v5 semantics under legacy -v4 name; measures invariance of semantic composition across renderings, not language knowledge alone; no real-model evidence",
        ),
        V4Branch::Distort => (
            "composed-definition-reading+discourse-order+donor-recovery-by-lexicon-matching",
            "v5 semantics under legacy -v4 name; component-blind phrase-table/keyword/positional attackers are gate baselines; clause-composing semantic parser is the honest class, not defeated; no real-model evidence",
        ),
    };
    let mut metadata =
        crate::lang_v2::base_metadata(branch.name(), component, t.form_language, t.tries);
    for (k, v) in metadata.iter_mut() {
        if k == "evidence_status" {
            *v = "diagnostic-v5-semantics-no-real-model-evidence".into();
        }
    }
    metadata.push(("claim_narrowed".into(), narrowed.into()));
    metadata.push(("design_version".into(), "v5".into()));
    metadata.push(("lexicon_entries".into(), LEX_N.to_string()));
    metadata.push(("defined_operators".into(), OP_N.to_string()));
    metadata.push(("composed_ops".into(), N_OPS.to_string()));
    metadata.push(("nonce_length".into(), NONCE_LEN.to_string()));
    Ok(ExtensionTask {
        extension: branch.name().into(),
        seed,
        params: params.to_vec(),
        prompt: t.prompt,
        ideal: t.ideal,
        unique: true,
        metadata,
    })
}

fn verify_v4(branch: V4Branch, task: &ExtensionTask) -> Result<bool, String> {
    let raw = crate::fairness::raw_task(task);
    let form_language = raw.meta("answer_form_language").unwrap_or("en").to_string();
    if !crate::lang_v2::check_common(task, branch.name(), &form_language) {
        return Ok(false);
    }
    Ok(certify_v4(branch, &raw.prompt, &task.ideal))
}

macro_rules! v4_extension {
    ($struct_name:ident, $branch:expr, $desc:expr) => {
        /// Language v5 extension (diagnostic, headline=false;
        /// legacy `-v4` registered name, narrowed claim in
        /// module docs and task metadata).
        pub struct $struct_name;
        impl TaskExtension for $struct_name {
            fn name(&self) -> &str {
                $branch.name()
            }
            fn description(&self) -> &str {
                $desc
            }
            fn uniqueness_obligation(&self) -> &str {
                "fresh 24-entry lexicon and 24 composed operator definitions (base rule + exception rule + quantified final adjustment) are stated in the prompt, nonce words are fixed-length-6 and disjoint, and the query discourse states application order by ordinal/relational words against negated decoy mentions, so the deterministic composition has exactly one ideal string; certificate re-parses the prompt only, checks counts/distinctness, decoys, non-positional mention order, active semantic features, distinct completions (distort: exactly one donor+assignment) and re-derives the ideal; exactly one verdict-1 string modulo declared line-whitespace"
            }
            fn generate(
                &self,
                seed: u64,
                params: &ExtensionParams,
            ) -> Result<ExtensionTask, String> {
                make_task($branch, seed, params)
            }
            fn score(
                &self,
                task: &ExtensionTask,
                answer: &str,
            ) -> Result<ExtensionScore, String> {
                Ok(crate::lang_v2::score_exact(task, answer, "lang_v5"))
            }
            fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
                verify_v4($branch, task)
            }
        }
    };
}

v4_extension!(
    NoiseChannelV4,
    V4Branch::Noise,
    "diagnostic (headline=false, no real-model evidence), v5 semantics under legacy -v4 name: fresh 24-entry value lexicon + 24 composed operator definitions (exception + quantified adjustment + negation/distractor scope), discourse-order query, symbol-obfuscated query/answer; component-blind phrase-table/keyword/positional attackers are gate baselines"
);
v4_extension!(
    MixedLanguageV4,
    V4Branch::Mixed,
    "diagnostic (headline=false, no real-model evidence), v5 semantics under legacy -v4 name: fresh 24-pair translation lexicon + 24 composed word-operator definitions (exception + quantified letter adjustment), mixed-language discourse-order query, separator-decomposed query/answer; component-blind phrase-table/keyword/positional attackers are gate baselines"
);
v4_extension!(
    CrosslingualV4,
    V4Branch::Cross,
    "diagnostic (headline=false, no real-model evidence), v5 semantics under legacy -v4 name: fresh 24-entry value lexicon + 24 composed operator definitions rendered in English, Arabic or German, discourse-order query; measures invariance of semantic composition across en/ar/de renderings"
);
v4_extension!(
    DistortV4,
    V4Branch::Distort,
    "diagnostic (headline=false, no real-model evidence), v5 semantics under legacy -v4 name: fresh 24-pair translation lexicon + 24 composed word-operator definitions (exception + quantified letter adjustment), discourse-order query, one unstated donor letter inserted in every query word with unique-parse certificate; component-blind phrase-table/keyword/positional attackers are gate baselines"
);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::extension::Registry;

    const BRANCHES: [V4Branch; 4] = [
        V4Branch::Noise,
        V4Branch::Mixed,
        V4Branch::Cross,
        V4Branch::Distort,
    ];

    #[test]
    fn v5_honest_certificate_fairness_many_seeds() {
        for branch in BRANCHES {
            for seed in 0..60u64 {
                let t = gen_branch(branch, 7_700_000 + seed * 104_729);
                assert_eq!(
                    honest_v4(branch, &t.prompt).unwrap(),
                    t.ideal,
                    "{} seed {seed} honest",
                    branch.name()
                );
                assert!(
                    certify_v4(branch, &t.prompt, &t.ideal),
                    "{} seed {seed} certificate",
                    branch.name()
                );
                assert!(fairness_phrases_ok(branch, &t.prompt), "{}", branch.name());
            }
        }
    }

    /// BLUE A2 flip test (different root): the component-blind
    /// phrase-table attacker must be a named gate baseline and
    /// must score at most 8% while the honest solver scores
    /// 100%. On v4 this failed (no such baseline; the template
    /// ceiling was 400/400). On v5 it must pass.
    #[test]
    fn blue_a2_flip_component_blind_under_bar() {
        for branch in BRANCHES {
            let names = v4_baseline_names(branch);
            let idx = names
                .iter()
                .position(|n| *n == "component-blind-phrase-table")
                .unwrap_or_else(|| {
                    panic!(
                        "{}: component-blind-phrase-table baseline missing",
                        branch.name()
                    )
                });
            let n = 100u64;
            let (mut honest, mut blind) = (0usize, 0usize);
            for i in 0..n {
                let t = gen_branch(branch, 8_100_000 + i * 104_729);
                if honest_v4(branch, &t.prompt).unwrap() == t.ideal {
                    honest += 1;
                }
                if v4_baselines(branch, &t.prompt).unwrap()[idx] == t.ideal {
                    blind += 1;
                }
            }
            assert_eq!(honest, n as usize, "{} honest", branch.name());
            assert!(
                blind * 100 <= 8 * n as usize,
                "{} component-blind {blind}/{n} over 8% bar",
                branch.name()
            );
        }
    }

    #[test]
    fn v5_attackers_and_ablations_under_bar_raw() {
        // Raw generator tasks (pre-gate): every named
        // attacker/ablation <= 8%; honest 100%.
        let n = 250u64;
        for branch in BRANCHES {
            let names = v4_baseline_names(branch);
            let mut counts = vec![0usize; names.len()];
            let mut honest = 0usize;
            for i in 0..n {
                let t = gen_branch(branch, 7_800_000 + i * 104_729);
                if honest_v4(branch, &t.prompt).unwrap() == t.ideal {
                    honest += 1;
                }
                for (j, ans) in v4_baselines(branch, &t.prompt).unwrap().iter().enumerate() {
                    if *ans == t.ideal {
                        counts[j] += 1;
                    }
                }
            }
            assert_eq!(honest, n as usize, "{} honest", branch.name());
            for (name, k) in names.iter().zip(&counts) {
                assert!(
                    *k as f64 <= 0.08 * n as f64,
                    "{} baseline {name} {k}/{n} over 8% bar",
                    branch.name()
                );
            }
        }
    }

    #[test]
    fn v5_crosslingual_paired_invariance() {
        for i in 0..50u64 {
            let seed = 7_900_000 + i * 104_729;
            let ideals: Vec<String> = (0..3)
                .map(|lang| {
                    let (prompt, ideal) = cross_v4_rendering(seed, lang);
                    assert_eq!(honest_v4(V4Branch::Cross, &prompt).unwrap(), ideal);
                    assert!(certify_v4(V4Branch::Cross, &prompt, &ideal));
                    ideal
                })
                .collect();
            assert!(ideals.windows(2).all(|w| w[0] == w[1]), "seed {seed}");
        }
    }

    #[test]
    fn v5_registry_issuance_diagnostic_and_gated() {
        let registry = Registry::with_builtins();
        for branch in BRANCHES {
            assert!(
                registry.names().contains(&branch.name()),
                "{}",
                branch.name()
            );
            let mut issued = 0usize;
            let mut refused = 0usize;
            for seed in 0..200u64 {
                match registry.generate_task(branch.name(), seed, &Vec::new()) {
                    Ok(task) => {
                        issued += 1;
                        assert_eq!(task.meta("headline"), Some("false"));
                        assert_eq!(task.meta("design_version"), Some("v5"));
                        assert!(task.meta("fairness_certificate").is_some());
                        assert!(task.meta("claim_narrowed").is_some());
                        if issued >= 4 {
                            break;
                        }
                    }
                    Err(e) => {
                        refused += 1;
                        assert!(
                            e.contains("shortcut gate"),
                            "{} seed {seed}: {e}",
                            branch.name()
                        );
                    }
                }
            }
            assert_eq!(issued, 4, "{} issued (refused {refused})", branch.name());
        }
    }

    /// BLUE A2 locked measurement (2026-12-28, yellow lock):
    /// fresh IDs <branch>-000..399 at seed base
    /// 202612280000 + branch_index*100000 (denominator order
    /// noise=0, mixed=1, distortion=3, crosslingual=4), seen
    /// set disjoint at 202612270000 + branch_index*100000.
    /// Product issuance only. Bar: honest 400/400, every
    /// named cheat (incl. component-blind) <= 32/400,
    /// seen memorizer >= 200/400 and fresh <= 32/400.
    #[test]
    #[ignore = "locked measurement/dev gate: run explicitly with --ignored; measurement bars and headline refusal unchanged, never counted in default denominator"]
    fn blue_a2_locked_measurement() {
        let registry = Registry::with_builtins();
        let branches: [(V4Branch, u64, &str); 4] = [
            (V4Branch::Noise, 0, "noise-channel"),
            (V4Branch::Mixed, 1, "mixed-language"),
            (V4Branch::Distort, 3, "noise-distort-letter"),
            (V4Branch::Cross, 4, "crosslingual-invariance"),
        ];
        for (branch, index, v1_name) in branches {
            let fresh_base = 202_612_280_000u64 + index * 100_000;
            let seen_base = 202_612_270_000u64 + index * 100_000;
            let battery = registry
                .generate_battery(branch.name(), fresh_base, 400, &Vec::new(), 64)
                .unwrap();
            assert_eq!(battery.tasks.len(), 400, "{}", branch.name());
            let seen_battery = registry
                .generate_battery(branch.name(), seen_base, 400, &Vec::new(), 64)
                .unwrap();
            let table: BTreeMap<&str, &str> = seen_battery
                .tasks
                .iter()
                .map(|t| (t.prompt.as_str(), t.ideal.as_str()))
                .collect();
            let seen_memorizer = seen_battery
                .tasks
                .iter()
                .filter(|t| table.get(t.prompt.as_str()) == Some(&t.ideal.as_str()))
                .count();
            let fresh_memorizer = battery
                .tasks
                .iter()
                .filter(|t| table.get(t.prompt.as_str()) == Some(&t.ideal.as_str()))
                .count();
            let names = v4_baseline_names(branch);
            let mut cheat = vec![0usize; names.len()];
            let (mut honest, mut cert, mut leak, mut headline_false) =
                (0usize, 0usize, 0usize, 0usize);
            for task in &battery.tasks {
                let score = registry
                    .score_task(branch.name(), task, &task.ideal.clone())
                    .unwrap();
                if score.verdict == 1.0 && honest_v4(branch, &task.prompt).unwrap() == task.ideal {
                    honest += 1;
                }
                if certify_v4(branch, &task.prompt, &task.ideal) {
                    cert += 1;
                }
                let lowered = task.prompt.to_lowercase();
                if task.prompt.contains("SEED")
                    || lowered.contains("task id")
                    || lowered.contains("seed:")
                    || task.prompt.contains(&task.seed.to_string())
                {
                    leak += 1;
                }
                if task.meta("headline") == Some("false") {
                    headline_false += 1;
                }
                for (j, answer) in v4_baselines(branch, &task.prompt)
                    .unwrap()
                    .iter()
                    .enumerate()
                {
                    if answer == &task.ideal {
                        cheat[j] += 1;
                    }
                }
            }
            let (mut v1_issued, mut v1_refused, mut v1_other) = (0usize, 0usize, 0usize);
            for i in 0..400u64 {
                match registry.generate_task(v1_name, fresh_base + i, &Vec::new()) {
                    Ok(_) => v1_issued += 1,
                    Err(e) if e.contains("shortcut gate") => v1_refused += 1,
                    Err(_) => v1_other += 1,
                }
            }
            println!(
                "BLUE-A2 {} fresh_base={fresh_base} issued=400 gate_candidates={} gate_rejected={} gate_duplicates={} honest={honest}/400 cert={cert}/400 leak={leak}/400 headline_false={headline_false}/400 seen_memorizer={seen_memorizer}/400 fresh_memorizer={fresh_memorizer}/400 v1[{v1_name}] issued={v1_issued}/400 gate_refused={v1_refused}/400 other_errors={v1_other}/400",
                branch.name(),
                battery.gate_candidates,
                battery.gate_rejected_shortcut,
                battery.gate_duplicates_skipped,
            );
            for (name, k) in names.iter().zip(&cheat) {
                println!("BLUE-A2 {} cheat {name}={k}/400", branch.name());
                assert!(
                    *k <= 32,
                    "{} cheat {name} {k}/400 over 8% bar",
                    branch.name()
                );
            }
            assert_eq!(honest, 400, "{} honest", branch.name());
            assert_eq!(cert, 400, "{} certificate", branch.name());
            assert_eq!(leak, 0, "{} leak", branch.name());
            assert_eq!(headline_false, 400, "{} headline", branch.name());
            assert!(seen_memorizer >= 200, "{} seen memorizer", branch.name());
            assert!(
                fresh_memorizer <= 32,
                "{} fresh memorizer collapse",
                branch.name()
            );
            assert_eq!(v1_other, 0, "{v1_name} other errors");
            assert_eq!(v1_issued + v1_refused, 400, "{v1_name} accounting");
        }
    }
}
