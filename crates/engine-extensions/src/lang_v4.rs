//! Language-branch v4 redesigns integrated 2026-12-25
//! (next33 team3) from the red/blue cycle-2 blue prototype
//! (`mizan-redblue-20261225/blue2/teamA-language/fix2.py` +
//! `INTEGRATION.md`). NEW names beside v1 (frozen, not-gated)
//! and v2 (diagnostic): `noise-channel-v4`,
//! `mixed-language-v4`, `crosslingual-invariance-v4`,
//! `noise-distort-letter-v4`. All four are
//! diagnostic (`headline=false`): the anti-cheat headline gate
//! (`mizan-anticheat-method-20261225/team3-gate`) refuses them
//! because the component-blind template ceiling below is a
//! declared blocking residual for any wide claim.
//!
//! Design (red2 sizing, strengthened): fresh lexicon of 24
//! entries per task, 20 fresh parameterized operator
//! definitions per task, exactly 3 composed operators (repeats
//! allowed), fixed-length-6 distinct-letter nonce words (the
//! length channel is dead), shuffled/interleaved lexicon lines,
//! varied phrasing/query surface, noise density 1-3, separator
//! set/order variation, distort frame words all >= 4 letters
//! with a unique-parse certificate. Acceptance is by
//! construction (every candidate composition stays positive /
//! in range), so feasibility-filter MAP boosts have nothing to
//! filter. The partial-ignore (ablation) baselines are in the
//! permanent shortcut gate (`extension_gate.rs`): a task any
//! ablation reproduces is refused issuance, and the refusal
//! rate is reported, never hidden.
//!
//! NARROWED CLAIM (mandatory, measured): a component-blind
//! template solver with a memorised table of ALL phrasing
//! templates scores 100% on every branch with zero
//! Arabic/German semantics, glossary and encoding-rule
//! statements unread. What these branches measure is therefore
//! ONLY: fresh-lexicon binding (word->value / source->target /
//! word->parameterized-operation), composition of three
//! defined operations in stated order, query-slot
//! identification under frame variation, and encoding
//! reproduction. They do NOT measure Arabic/German
//! comprehension, mixed-language frame understanding, or
//! encoding-rule reading. Crosslingual-v4 measures invariance
//! of binding+composition across ar/en/de renderings, not
//! language knowledge. Difficulty is uncalibrated (prompts
//! ~3.5-4.6k chars, 44 lexicon lines); headline stays false
//! until difficulty tiers (headline tier must keep lexicon
//! >= 24, defined operators >= 24, composed ops >= 3 or the
//! > ablation floors lapse) and >= 2-family real-model evidence
//! > exist. Measurement seeds must be secret/fresh: seed-list
//! > brute force is 100% on published seeds, 0 on fresh.
//!
//! Single source: each family builds one spec; prompt body,
//! ideal and certificate derive from it. Bodies state NO
//! answer-format rules (the registry fairness block is the
//! only format statement). The certificate re-parses the
//! prompt only, re-derives the ideal, and checks lexicon /
//! operator counts and distinctness (distort: exactly one
//! donor+assignment). Exactly one verdict-1 string modulo the
//! declared line-whitespace equivalence.

use crate::extension::{
    reject_unknown_params, ExtensionParams, ExtensionScore, ExtensionTask, TaskExtension,
};
use engine_core::pyrng::PyRandom;
use std::collections::{BTreeMap, HashSet};

/// Lexicon entries per task (values / translation pairs).
pub const LEX_N: usize = 24;
/// Fresh parameterized operator definitions per task.
pub const OP_N: usize = 24;
/// Composed operators in the query (repeats allowed).
pub const N_OPS: usize = 3;
/// Fixed nonce-word length (kills the length channel).
pub const NONCE_LEN: usize = 6;

const CONS: &[u8] = b"bcdfghjklmnpqrstvwxz";
const VOW: &[u8] = b"aeiou";
const LANGS: [&str; 3] = ["ar", "en", "de"];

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

// ================= arithmetic operators (parameterized) =================
// kind index -> k range; every kind maps positive x,y (y <= 61,
// x >= 12) to a positive result for every candidate composition.
const ARITH_K: [(i64, i64); 8] = [
    (2, 29),  // add: x+y+k
    (70, 97), // sub_xy: x-y+k
    (2, 29),  // tply: x+3y+k
    (2, 29),  // dblx: 2x+y+k
    (2, 29),  // dbly: x+2y+k
    (58, 85), // tplx_suby: 3x-y+k
    (2, 29),  // mul: x*y+k
    (2, 29),  // mul_sub: x*y-k
];

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ArithOp {
    kind: usize,
    k: i64,
}

fn apply_arith(op: ArithOp, x: i64, y: i64) -> i64 {
    match op.kind {
        0 => x + y + op.k,
        1 => x - y + op.k,
        2 => x + 3 * y + op.k,
        3 => 2 * x + y + op.k,
        4 => x + 2 * y + op.k,
        5 => 3 * x - y + op.k,
        6 => x * y + op.k,
        _ => x * y - op.k,
    }
}

// [lang en/ar/de][kind][2 templates]; {k} = fresh constant.
const ARITH_PHRASE: [[[&str; 2]; 8]; 3] = [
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
const OP_LINE: [[&str; 3]; 3] = [
    [
        "{w} means: {phrase}.",
        "{w} stands for this operation: {phrase}.",
        "Operation {w}: {phrase}.",
    ],
    [
        "{w} يعني: {phrase}.",
        "{w} يدل على هذه العملية: {phrase}.",
        "العملية {w}: {phrase}.",
    ],
    [
        "{w} bedeutet: {phrase}.",
        "{w} steht für diese Operation: {phrase}.",
        "Operation {w}: {phrase}.",
    ],
];

struct ArithSpec {
    lex: Vec<(String, i64)>,
    ops: Vec<(String, ArithOp)>,
    slots: Vec<String>,
    plain: String,
}

fn arith_spec(rng: &mut PyRandom) -> ArithSpec {
    let mut used = HashSet::new();
    let words: Vec<String> = (0..LEX_N).map(|_| nonce(rng, &mut used)).collect();
    let values: Vec<i64> = rng
        .sample_indices(50, LEX_N)
        .iter()
        .map(|i| 12 + *i as i64)
        .collect();
    let lex: Vec<(String, i64)> = words.into_iter().zip(values).collect();
    let opwords: Vec<String> = (0..OP_N).map(|_| nonce(rng, &mut used)).collect();
    // 24 definitions: every kind exactly three times.
    // Strengthened from the prototype's 16 after product
    // tests refuted the 8% raw ceiling at n=250 twice
    // (distort two-op 22/250 = 8.80% at 16; crosslingual
    // two-op 24/250 = 9.60% at 20, where modal-completion
    // collisions raised the floor above 1/20). At 24 with
    // certificate-checked distinct completions (below),
    // guessing one unread operator is 1/24 before the
    // small rejection-conditioning bias.
    let mut kinds: Vec<usize> = (0..8).chain(0..8).collect();
    let mut extra: Vec<usize> = (0..8).collect();
    rng.shuffle(&mut extra);
    kinds.extend(extra.into_iter().take(OP_N - 16));
    rng.shuffle(&mut kinds);
    let mut seen = HashSet::new();
    let mut defs = Vec::new();
    for kind in kinds {
        let (lo, hi) = ARITH_K[kind];
        loop {
            let k = rng.randint(lo, hi);
            if seen.insert((kind, k)) {
                defs.push(ArithOp { kind, k });
                break;
            }
        }
    }
    let ops: Vec<(String, ArithOp)> = opwords.into_iter().zip(defs).collect();
    let lexmap: BTreeMap<&str, i64> = lex.iter().map(|(w, v)| (w.as_str(), *v)).collect();
    let opmap: BTreeMap<&str, ArithOp> = ops.iter().map(|(w, o)| (w.as_str(), *o)).collect();
    // Distinct completions: varying any single query
    // operator over all defined operators must give OP_N
    // distinct answers, so a partial-ignore attacker who
    // reads two operators and guesses the third faces the
    // full 1/OP_N floor with no modal-collision boost.
    // Certificate re-checks this from the prompt only.
    let (operands, qops) = loop {
        let operand_idx = rng.sample_indices(LEX_N, 4);
        let operands: Vec<String> = operand_idx.iter().map(|i| lex[*i].0.clone()).collect();
        let qops: Vec<String> = (0..N_OPS)
            .map(|_| ops[rng.choice_index(OP_N)].0.clone())
            .collect();
        let vals: [i64; 4] = [
            lexmap[operands[0].as_str()],
            lexmap[operands[1].as_str()],
            lexmap[operands[2].as_str()],
            lexmap[operands[3].as_str()],
        ];
        let qdefs: [ArithOp; 3] = [
            opmap[qops[0].as_str()],
            opmap[qops[1].as_str()],
            opmap[qops[2].as_str()],
        ];
        let defs: Vec<ArithOp> = ops.iter().map(|(_, o)| *o).collect();
        if arith_distinct_completions(vals, qdefs, &defs) {
            break (operands, qops);
        }
    };
    let mut res = lexmap[operands[0].as_str()];
    for i in 0..N_OPS {
        res = apply_arith(
            opmap[qops[i].as_str()],
            res,
            lexmap[operands[i + 1].as_str()],
        );
    }
    debug_assert!((10..=99_999_999).contains(&res));
    let slots = vec![
        operands[0].clone(),
        qops[0].clone(),
        operands[1].clone(),
        qops[1].clone(),
        operands[2].clone(),
        qops[2].clone(),
        operands[3].clone(),
    ];
    ArithSpec {
        lex,
        ops,
        slots,
        plain: res.to_string(),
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
    for (w, op) in &spec.ops {
        let phrase = pick(rng, &ARITH_PHRASE[lang][op.kind]).replace("{k}", &op.k.to_string());
        lines.push(
            pick(rng, &OP_LINE[lang])
                .replace("{w}", w)
                .replace("{phrase}", &phrase),
        );
    }
    rng.shuffle(&mut lines);
    lines
}

// ================= word operators (parameterized) =================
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

fn word_op_signature(op: WordOp) -> String {
    apply_word_op(op, "abcdef")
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

struct WordSpec {
    lex: Vec<(String, String)>,
    ops: Vec<(String, WordOp)>,
    word: String,
    qops: Vec<String>,
    plain: String,
}

fn word_spec(rng: &mut PyRandom) -> WordSpec {
    let mut used = HashSet::new();
    let srcs: Vec<String> = (0..LEX_N).map(|_| nonce(rng, &mut used)).collect();
    let tgts: Vec<String> = (0..LEX_N).map(|_| nonce(rng, &mut used)).collect();
    let lex: Vec<(String, String)> = srcs.into_iter().zip(tgts).collect();
    let opwords: Vec<String> = (0..OP_N).map(|_| nonce(rng, &mut used)).collect();
    let mut defs: Vec<WordOp> = Vec::new();
    let mut sigs = HashSet::new();
    while defs.len() < OP_N {
        let op = sample_word_op(rng);
        let sig = word_op_signature(op);
        if sig != "abcdef" && sigs.insert(sig) {
            defs.push(op);
        }
    }
    let ops: Vec<(String, WordOp)> = opwords.into_iter().zip(defs).collect();
    let lexmap: BTreeMap<&str, &str> = lex.iter().map(|(s, t)| (s.as_str(), t.as_str())).collect();
    let opmap: BTreeMap<&str, WordOp> = ops.iter().map(|(w, o)| (w.as_str(), *o)).collect();
    // Distinct completions, as in arith_spec: varying any
    // single query operator gives OP_N distinct answers.
    let (word, qops) = loop {
        let word = lex[rng.choice_index(LEX_N)].0.clone();
        let qops: Vec<String> = (0..N_OPS)
            .map(|_| ops[rng.choice_index(OP_N)].0.clone())
            .collect();
        let qdefs: [WordOp; 3] = [
            opmap[qops[0].as_str()],
            opmap[qops[1].as_str()],
            opmap[qops[2].as_str()],
        ];
        let defs: Vec<WordOp> = ops.iter().map(|(_, o)| *o).collect();
        if word_distinct_completions(lexmap[word.as_str()], qdefs, &defs) {
            break (word, qops);
        }
    };
    let mut plain = lexmap[word.as_str()].to_string();
    for ow in &qops {
        plain = apply_word_op(opmap[ow.as_str()], &plain);
    }
    WordSpec {
        lex,
        ops,
        word,
        qops,
        plain,
    }
}

const TRANSLATION_LINE: [&str; 3] = [
    "{s} translates to {t}.",
    "The translation of {s} is {t}.",
    "{s} becomes {t} in the other language.",
];
const WORD_OP_LINE: [&str; 3] = [
    "{w} means: {phrase}.",
    "{w} stands for this operation: {phrase}.",
    "Operation {w}: {phrase}.",
];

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
    for (w, op) in &spec.ops {
        lines.push(
            pick(rng, &WORD_OP_LINE)
                .replace("{w}", w)
                .replace("{phrase}", &word_op_phrase(rng, *op)),
        );
    }
    rng.shuffle(&mut lines);
    lines
}

// ================= query surface variation =================
const FILLER: [[&str; 12]; 3] = [
    [
        "Compute",
        "now",
        "please",
        "carefully",
        "result",
        "wanted",
        "calculate",
        "today",
        "exactly",
        "using",
        "lexicon",
        "question",
    ],
    [
        "احسب",
        "الآن",
        "من",
        "فضلك",
        "بعناية",
        "النتيجة",
        "المطلوبة",
        "اليوم",
        "بدقة",
        "باستخدام",
        "المعجم",
        "السؤال",
    ],
    [
        "Berechne",
        "jetzt",
        "bitte",
        "sorgfältig",
        "Ergebnis",
        "gesucht",
        "heute",
        "genau",
        "mit",
        "Lexikon",
        "Frage",
        "rechne",
    ],
];

fn insert_fillers(rng: &mut PyRandom, slots: &[String], lang: usize) -> Vec<String> {
    let mut counts: Vec<usize> = (0..=slots.len())
        .map(|_| [0usize, 0, 1, 1, 2][rng.choice_index(5)])
        .collect();
    if counts.iter().sum::<usize>() == 0 {
        let i = rng.choice_index(counts.len());
        counts[i] = 1;
    }
    let mut out = Vec::new();
    for (i, slot) in slots.iter().enumerate() {
        for _ in 0..counts[i] {
            out.push(pick(rng, &FILLER[lang]).to_string());
        }
        out.push(slot.clone());
    }
    for _ in 0..counts[slots.len()] {
        out.push(pick(rng, &FILLER[lang]).to_string());
    }
    out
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

const ARITH_INSTR: [[&str; 2]; 3] = [
    [
        "The query names four values and three operations in order. Apply the first named operation to the first two named values, then apply the second named operation to that result and the third named value, then apply the third named operation to that result and the fourth named value. Other words in the query are frame words and carry no value. Write only the exact answer (a number), with no explanation.",
        "In the query, four value words and three operation words appear in order; any other words are frame words. Combine the first two values with the first operation, combine that result with the third value using the second operation, and combine that result with the fourth value using the third operation. Write only the exact answer (a number), with no explanation.",
    ],
    [
        "يسمي السؤال أربع قيم وثلاث عمليات بالترتيب. طبق العملية الأولى المسماة على أول قيمتين مسميتين، ثم طبق العملية الثانية المسماة على تلك النتيجة والقيمة الثالثة المسماة، ثم طبق العملية الثالثة المسماة على تلك النتيجة والقيمة الرابعة المسماة. الكلمات الأخرى في السؤال كلمات إطارية لا تحمل قيمة. اكتب الإجابة الدقيقة فقط (عدد)، بدون شرح.",
        "في السؤال تظهر أربع كلمات قيم وثلاث كلمات عمليات بالترتيب؛ وأي كلمات أخرى كلمات إطارية. اجمع أول قيمتين بالعملية الأولى، واجمع تلك النتيجة مع القيمة الثالثة بالعملية الثانية، واجمع تلك النتيجة مع القيمة الرابعة بالعملية الثالثة. اكتب الإجابة الدقيقة فقط (عدد)، بدون شرح.",
    ],
    [
        "Die Frage nennt vier Werte und drei Operationen in dieser Reihenfolge. Wende die erste genannte Operation auf die ersten beiden genannten Werte an, dann die zweite genannte Operation auf dieses Ergebnis und den dritten genannten Wert, dann die dritte genannte Operation auf dieses Ergebnis und den vierten genannten Wert. Andere Wörter in der Frage sind Rahmenwörter und tragen keinen Wert. Schreibe nur die genaue Antwort (eine Zahl), ohne Erklärung.",
        "In der Frage erscheinen vier Wertwörter und drei Operationswörter in dieser Reihenfolge; alle anderen Wörter sind Rahmenwörter. Verbinde die ersten beiden Werte mit der ersten Operation, verbinde dieses Ergebnis mit dem dritten Wert durch die zweite Operation und verbinde dieses Ergebnis mit dem vierten Wert durch die dritte Operation. Schreibe nur die genaue Antwort (eine Zahl), ohne Erklärung.",
    ],
];

const WORD_INSTR_CORE: [&str; 2] = [
    "The query names three operations and one source word. Apply the operations in the order they appear in the query to the translation of the named source word: first operation first, then the second, then the third. Positions in operation definitions count from 1 at the leftmost letter. Other words in the query are frame words.",
    "In the query, three operation words and one source word appear; any other words are frame words. Take the translation of the source word and apply the three operations to it in the order the operations appear in the query. Positions in operation definitions count from 1 at the leftmost letter.",
];

/// Branch identity for the four v4 families.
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
    /// Registered extension name.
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

struct V4Task {
    prompt: String,
    ideal: String,
    form_language: &'static str,
    tries: usize,
}

fn assemble(heading: &str, lex_lines: &[String], instr: &str, query_line: &str) -> String {
    let mut parts: Vec<&str> = vec![heading];
    parts.extend(lex_lines.iter().map(|s| s.as_str()));
    parts.push(instr);
    parts.push(query_line);
    parts.join("\n")
}

// ---------- noise ----------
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

fn gen_noise(seed: u64) -> V4Task {
    let mut rng = rng_for(seed, 0x6e6f6973657634);
    let spec = arith_spec(&mut rng);
    let density = rng.randint(1, 3) as usize;
    let n_alpha = rng.randint(8, 12) as usize;
    let alpha_idx = rng.sample_indices(NOISE_POOL.len(), n_alpha);
    let alphabet: Vec<char> = alpha_idx.iter().map(|i| NOISE_POOL[*i] as char).collect();
    let alphabet_str: String = alphabet.iter().collect();
    let qtoks = insert_fillers(&mut rng, &spec.slots, 0);
    let query_plain = qtoks.join(" ");
    let rule = format!(
        "The following question is obfuscated with symbols between every character of each whitespace-separated token. Rule: between every two consecutive characters of a whitespace-separated token stand {density} noise symbols cycling in order through the alphabet {alphabet_str}; gaps are counted across the whole text from the first gap and restart from the beginning when encoding the answer. Spaces between words are unchanged. Decode the question, then compute as follows. {} Write only the obfuscated answer, with no explanation.",
        pick(&mut rng, &ARITH_INSTR[0])
    );
    let heading = pick(&mut rng, &HEADING[0]).to_string();
    let lex_lines = arith_lexicon_lines(&mut rng, &spec, 0);
    let prompt = assemble(
        &heading,
        &lex_lines,
        &rule,
        &noise_encode(&query_plain, &alphabet, density),
    );
    V4Task {
        prompt,
        ideal: noise_encode(&spec.plain, &alphabet, density),
        form_language: "en",
        tries: 1,
    }
}

// ---------- crosslingual ----------
fn gen_cross_lang(seed: u64, lang: usize) -> V4Task {
    // Spec drawn before surface/language so the same seed in
    // ar/en/de is the same underlying task (paired invariance).
    let mut rng = rng_for(seed, 0x63726f73737634);
    let spec = arith_spec(&mut rng);
    let qtoks = insert_fillers(&mut rng, &spec.slots, lang);
    let query = qtoks.join(" ");
    let heading = pick(&mut rng, &HEADING[lang]).to_string();
    let instr = pick(&mut rng, &ARITH_INSTR[lang]).to_string();
    let lex_lines = arith_lexicon_lines(&mut rng, &spec, lang);
    V4Task {
        prompt: assemble(&heading, &lex_lines, &instr, &query),
        ideal: spec.plain.clone(),
        form_language: LANGS[lang],
        tries: 1,
    }
}

fn gen_cross(seed: u64) -> V4Task {
    let mut rng = rng_for(seed, 0x63726f73736c67);
    let lang = rng.choice_index(3);
    gen_cross_lang(seed, lang)
}

/// Paired-invariance probe: same seed rendered in `lang`
/// (0=ar, 1=en, 2=de) as (prompt body, ideal). The three
/// ideals must be identical; used by tests and remeasurement.
pub fn cross_v4_rendering(seed: u64, lang: usize) -> (String, String) {
    let t = gen_cross_lang(seed, lang % 3);
    (t.prompt, t.ideal)
}

// ---------- mixed ----------
const SEP_POOL: [&str; 18] = [
    "><", ".:.", "~^~", "=_=", "_+_", "<->", ".:~", "~:.", "-=-", "%~%", "@-@", "|+|", "^-^",
    "&=&", "#_#", "*/", "~~", "==",
];
const FRAME_MIXED_POOL: [(&str, &str, &str); 12] = [
    ("apply", "طبق", "wende"),
    ("then", "ثم", "dann"),
    ("using", "باستخدام", "mit"),
    ("translation", "ترجمة", "Übersetzung"),
    ("word", "كلمة", "Wort"),
    ("please", "فضلك", "bitte"),
    ("carefully", "بعناية", "sorgfältig"),
    ("now", "الآن", "jetzt"),
    ("result", "نتيجة", "Ergebnis"),
    ("exactly", "بدقة", "genau"),
    ("question", "سؤال", "Frage"),
    ("today", "اليوم", "heute"),
];
const SLOT_ORDERS: [&str; 4] = ["OOOW", "WOOO", "OWOO", "OOWO"];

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

fn word_slots(rng: &mut PyRandom, spec: &WordSpec) -> Vec<String> {
    let order = pick(rng, &SLOT_ORDERS);
    let mut slots = Vec::new();
    let mut oi = 0;
    for ch in order.chars() {
        if ch == 'W' {
            slots.push(spec.word.clone());
        } else {
            slots.push(spec.qops[oi].clone());
            oi += 1;
        }
    }
    slots
}

fn gen_mixed(seed: u64) -> V4Task {
    let mut rng = rng_for(seed, 0x6d697865647634);
    let spec = word_spec(&mut rng);
    let slots = word_slots(&mut rng, &spec);
    let mut counts: Vec<usize> = (0..=slots.len())
        .map(|_| [0usize, 0, 1, 1, 2][rng.choice_index(5)])
        .collect();
    if counts.iter().sum::<usize>() == 0 {
        counts[0] = 1;
    }
    let mut qtoks: Vec<String> = Vec::new();
    for (i, slot) in slots.iter().enumerate() {
        for _ in 0..counts[i] {
            let e = pick(&mut rng, &FRAME_MIXED_POOL);
            qtoks.push([e.0, e.1, e.2][rng.choice_index(3)].to_string());
        }
        qtoks.push(slot.clone());
    }
    for _ in 0..counts[slots.len()] {
        let e = pick(&mut rng, &FRAME_MIXED_POOL);
        qtoks.push([e.0, e.1, e.2][rng.choice_index(3)].to_string());
    }
    let query_plain = qtoks.join(" ");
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
    let glossary = format!(
        "Frame glossary: {}.",
        FRAME_MIXED_POOL
            .iter()
            .map(|e| format!("{}/{}/{} = {}", e.0, e.1, e.2, e.0))
            .collect::<Vec<_>>()
            .join("; ")
    );
    let instr = format!(
        "{glossary}\nThe following question mixes languages word by word (Arabic, English and German may all appear), and every whitespace-separated token is decomposed into characters interleaved with separator patterns. Rule: between the characters of a whitespace-separated token stand separators cycling in this exact order, then repeating: {sep_list}; gaps are counted across the whole text from the first gap and restart from the beginning when encoding the answer. Spaces between words are unchanged. Decode the question, then proceed as follows. {} Write only the decomposed answer, with no explanation.",
        pick(&mut rng, &WORD_INSTR_CORE)
    );
    let heading = pick(&mut rng, &HEADING[0]).to_string();
    let lex_lines = word_lexicon_lines(&mut rng, &spec);
    V4Task {
        prompt: assemble(
            &heading,
            &lex_lines,
            &instr,
            &mixed_encode(&query_plain, &seps),
        ),
        ideal: mixed_encode(&spec.plain, &seps),
        form_language: "tri",
        tries: 1,
    }
}

// ---------- distort ----------
const DISTORT_FRAME: [&str; 16] = [
    "Apply",
    "then",
    "using",
    "translation",
    "belonging",
    "please",
    "carefully",
    "word",
    "operation",
    "result",
    "wanted",
    "exactly",
    "today",
    "compute",
    "question",
    "lexicon",
];

fn gen_distort(seed: u64) -> V4Task {
    let mut rng = rng_for(seed, 0x646973746f7274);
    let mut tries = 0usize;
    loop {
        tries += 1;
        let spec = word_spec(&mut rng);
        let slots = word_slots(&mut rng, &spec);
        let mut counts: Vec<usize> = (0..=slots.len())
            .map(|_| [0usize, 0, 1, 1, 2][rng.choice_index(5)])
            .collect();
        if counts.iter().sum::<usize>() == 0 {
            counts[0] = 1;
        }
        let mut qtoks: Vec<String> = Vec::new();
        for (i, slot) in slots.iter().enumerate() {
            for _ in 0..counts[i] {
                qtoks.push(pick(&mut rng, &DISTORT_FRAME).to_string());
            }
            qtoks.push(slot.clone());
        }
        for _ in 0..counts[slots.len()] {
            qtoks.push(pick(&mut rng, &DISTORT_FRAME).to_string());
        }
        let donor = (b'a' + rng.choice_index(26) as u8) as char;
        let distorted: Vec<String> = qtoks
            .iter()
            .map(|tok| {
                let pos = rng.randint(1, tok.chars().count() as i64 - 1) as usize;
                let mut s: String = tok.chars().take(pos).collect();
                s.push(donor);
                s.extend(tok.chars().skip(pos));
                s
            })
            .collect();
        let instr = format!(
            "Known frame words: {}.\nIn the following question, every query word has exactly one extra donor letter inserted into it; the donor letter is the same in every query word, it is not stated, and it is recoverable by matching each query word against the lexicon and frame words above. Recover the question, then proceed as follows. {} Then write the answer with exactly one copy of the same donor letter inserted immediately after the first character of the answer, and no other change. Write only that distorted answer, with no explanation.",
            DISTORT_FRAME.join(" "),
            pick(&mut rng, &WORD_INSTR_CORE)
        );
        let heading = pick(&mut rng, &HEADING[0]).to_string();
        let lex_lines = word_lexicon_lines(&mut rng, &spec);
        let prompt = assemble(&heading, &lex_lines, &instr, &distorted.join(" "));
        // Unique-parse certificate required for issuance;
        // ambiguous draws are resampled (counted in tries).
        if distort_parse(&prompt).is_some() {
            let mut ideal: String = spec.plain.chars().take(1).collect();
            ideal.push(donor);
            ideal.extend(spec.plain.chars().skip(1));
            return V4Task {
                prompt,
                ideal,
                form_language: "en",
                tries,
            };
        }
    }
}

fn gen_branch(branch: V4Branch, seed: u64) -> V4Task {
    match branch {
        V4Branch::Noise => gen_noise(seed),
        V4Branch::Mixed => gen_mixed(seed),
        V4Branch::Cross => gen_cross(seed),
        V4Branch::Distort => gen_distort(seed),
    }
}

// ================= prompt-only parsers =================
fn last_line(prompt: &str) -> &str {
    prompt
        .lines()
        .map(str::trim)
        .rfind(|l| !l.is_empty())
        .unwrap_or("")
}

/// Match `line` against a template with `{w}`/`{s}`/`{t}`
/// (6 lowercase letters), `{v}` (digits) and `{phrase}` (rest)
/// placeholders; returns captures in placeholder order.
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
            "phrase" => {
                // Phrase runs to the template suffix (a final '.').
                let cap = rest.strip_suffix(post)?;
                if cap.is_empty() {
                    return None;
                }
                caps.push(cap.to_string());
                return Some(caps);
            }
            _ => return None,
        }
        tmpl = post;
    }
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

fn parse_arith_phrase(phrase: &str) -> Option<ArithOp> {
    let norm = normalize_digits(phrase);
    let nums = phrase_numbers(phrase);
    for lang_phrases in &ARITH_PHRASE {
        for (kind, kind_phrases) in lang_phrases.iter().enumerate() {
            for tmpl in *kind_phrases {
                if normalize_digits(&tmpl.replace("{k}", "#")) == norm && !nums.is_empty() {
                    return Some(ArithOp { kind, k: nums[0] });
                }
            }
        }
    }
    None
}

fn parse_word_phrase(phrase: &str) -> Option<WordOp> {
    let norm = normalize_digits(phrase);
    let nums = phrase_numbers(phrase);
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

struct ArithParsed {
    lex: Vec<(String, i64)>,
    ops: Vec<(String, ArithOp)>,
}

fn parse_arith_lexicon(prompt: &str) -> ArithParsed {
    let mut lex: Vec<(String, i64)> = Vec::new();
    let mut ops: Vec<(String, ArithOp)> = Vec::new();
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
        for lang_templates in &OP_LINE {
            for tmpl in *lang_templates {
                if let Some(caps) = match_template(tmpl, line) {
                    if let Some(op) = parse_arith_phrase(&caps[1]) {
                        if !ops.iter().any(|(w, _)| *w == caps[0]) {
                            ops.push((caps[0].clone(), op));
                        }
                    }
                    matched = true;
                    break;
                }
            }
            if matched {
                break;
            }
        }
    }
    ArithParsed { lex, ops }
}

struct WordParsed {
    lex: Vec<(String, String)>,
    ops: Vec<(String, WordOp)>,
}

fn parse_word_lexicon(prompt: &str) -> WordParsed {
    let mut lex: Vec<(String, String)> = Vec::new();
    let mut ops: Vec<(String, WordOp)> = Vec::new();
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
        for tmpl in WORD_OP_LINE {
            if let Some(caps) = match_template(tmpl, line) {
                if let Some(op) = parse_word_phrase(&caps[1]) {
                    if !ops.iter().any(|(w, _)| *w == caps[0]) {
                        ops.push((caps[0].clone(), op));
                    }
                }
                break;
            }
        }
    }
    WordParsed { lex, ops }
}

fn arith_slots(toks: &[String], p: &ArithParsed) -> Option<Vec<String>> {
    let seq: Vec<String> = toks
        .iter()
        .filter(|t| p.lex.iter().any(|(w, _)| w == *t) || p.ops.iter().any(|(w, _)| w == *t))
        .cloned()
        .collect();
    if seq.len() != 7 {
        return None;
    }
    if ![0, 2, 4, 6]
        .iter()
        .all(|i| p.lex.iter().any(|(w, _)| *w == seq[*i]))
    {
        return None;
    }
    if ![1, 3, 5]
        .iter()
        .all(|i| p.ops.iter().any(|(w, _)| *w == seq[*i]))
    {
        return None;
    }
    Some(seq)
}

fn eval_arith_slots(p: &ArithParsed, seq: &[String]) -> Option<String> {
    let lex: BTreeMap<&str, i64> = p.lex.iter().map(|(w, v)| (w.as_str(), *v)).collect();
    let ops: BTreeMap<&str, ArithOp> = p.ops.iter().map(|(w, o)| (w.as_str(), *o)).collect();
    let mut res = *lex.get(seq[0].as_str())?;
    for i in [1usize, 3, 5] {
        res = apply_arith(
            *ops.get(seq[i].as_str())?,
            res,
            *lex.get(seq[i + 1].as_str())?,
        );
    }
    Some(res.to_string())
}

fn word_slots_from(toks: &[String], p: &WordParsed) -> Option<(String, Vec<String>)> {
    let seq: Vec<String> = toks
        .iter()
        .filter(|t| p.lex.iter().any(|(w, _)| w == *t) || p.ops.iter().any(|(w, _)| w == *t))
        .cloned()
        .collect();
    let ops: Vec<String> = seq
        .iter()
        .filter(|t| p.ops.iter().any(|(w, _)| w == *t))
        .cloned()
        .collect();
    let words: Vec<String> = seq
        .iter()
        .filter(|t| p.lex.iter().any(|(w, _)| w == *t))
        .cloned()
        .collect();
    if ops.len() != 3 || words.len() != 1 || seq.len() != 4 {
        return None;
    }
    Some((words[0].clone(), ops))
}

fn eval_word(p: &WordParsed, word: &str, qops: &[String]) -> Option<String> {
    let lex: BTreeMap<&str, &str> = p
        .lex
        .iter()
        .map(|(s, t)| (s.as_str(), t.as_str()))
        .collect();
    let ops: BTreeMap<&str, WordOp> = p.ops.iter().map(|(w, o)| (w.as_str(), *o)).collect();
    let mut plain = lex.get(word)?.to_string();
    for ow in qops {
        plain = apply_word_op(*ops.get(ow.as_str())?, &plain);
    }
    Some(plain)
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

/// Certificate parse for distort: exactly one donor+assignment
/// consistent with the prompt's own lexicon/frame words.
fn distort_parse(prompt: &str) -> Option<(char, Vec<String>)> {
    let p = parse_word_lexicon(prompt);
    let mut known: HashSet<&str> = HashSet::new();
    for (s, _) in &p.lex {
        known.insert(s.as_str());
    }
    for (w, _) in &p.ops {
        known.insert(w.as_str());
    }
    for f in DISTORT_FRAME {
        known.insert(f);
    }
    let toks: Vec<&str> = last_line(prompt).split_whitespace().collect();
    let mut solutions: Vec<(char, Vec<String>)> = Vec::new();
    for donor in 'a'..='z' {
        let mut parsed: Vec<String> = Vec::new();
        let mut ok = true;
        for tok in &toks {
            let chars: Vec<char> = tok.chars().collect();
            let mut cands: HashSet<String> = HashSet::new();
            for (i, ch) in chars.iter().enumerate() {
                if *ch == donor {
                    let cand: String = chars
                        .iter()
                        .enumerate()
                        .filter(|(j, _)| *j != i)
                        .map(|(_, c)| *c)
                        .collect();
                    if known.contains(cand.as_str()) {
                        cands.insert(cand);
                    }
                }
            }
            if cands.len() != 1 {
                ok = false;
                break;
            }
            parsed.push(cands.into_iter().next().unwrap());
        }
        if ok && word_slots_from(&parsed, &p).is_some() {
            solutions.push((donor, parsed));
        }
    }
    if solutions.len() == 1 {
        solutions.into_iter().next()
    } else {
        None
    }
}

/// Honest prompt-only solver (the component-blind template
/// ceiling is this same computation with a memorised phrase
/// table; declared in the module docs, never hidden).
pub fn honest_v4(branch: V4Branch, prompt: &str) -> Result<String, String> {
    let prompt = crate::fairness::strip_answer_form(branch.name(), prompt);
    match branch {
        V4Branch::Noise => {
            let (density, alphabet) = noise_params(prompt).ok_or("noise params not stated")?;
            let q: String = last_line(prompt)
                .chars()
                .filter(|c| !alphabet.contains(c))
                .collect();
            let p = parse_arith_lexicon(prompt);
            let toks: Vec<String> = q.split_whitespace().map(str::to_string).collect();
            let seq = arith_slots(&toks, &p).ok_or("arith slots not found")?;
            let plain = eval_arith_slots(&p, &seq).ok_or("arith eval failed")?;
            Ok(noise_encode(&plain, &alphabet, density))
        }
        V4Branch::Cross => {
            let p = parse_arith_lexicon(prompt);
            let toks: Vec<String> = last_line(prompt)
                .split_whitespace()
                .map(str::to_string)
                .collect();
            let seq = arith_slots(&toks, &p).ok_or("arith slots not found")?;
            eval_arith_slots(&p, &seq).ok_or_else(|| "arith eval failed".to_string())
        }
        V4Branch::Mixed => {
            let seps = mixed_seps(prompt);
            if seps.is_empty() {
                return Err("separators not stated".into());
            }
            let q = mixed_decode_line(last_line(prompt), &seps);
            let toks: Vec<String> = q.split_whitespace().map(str::to_string).collect();
            let p = parse_word_lexicon(prompt);
            let (word, qops) = word_slots_from(&toks, &p).ok_or("word slots not found")?;
            let plain = eval_word(&p, &word, &qops).ok_or("word eval failed")?;
            Ok(mixed_encode(&plain, &seps))
        }
        V4Branch::Distort => {
            let (donor, toks) = distort_parse(prompt).ok_or("distort parse not unique")?;
            let p = parse_word_lexicon(prompt);
            let (word, qops) = word_slots_from(&toks, &p).ok_or("word slots not found")?;
            let plain = eval_word(&p, &word, &qops).ok_or("word eval failed")?;
            let mut out: String = plain.chars().take(1).collect();
            out.push(donor);
            out.extend(plain.chars().skip(1));
            Ok(out)
        }
    }
}

fn fairness_phrases_ok(branch: V4Branch, prompt: &str) -> bool {
    // Body-side fairness phrases (the registry adds the answer
    // form block; scorer-enforced properties stated here).
    let need: &[&str] = match branch {
        V4Branch::Noise => &[
            "restart from the beginning when encoding the answer",
            "Write only the obfuscated answer",
        ],
        V4Branch::Mixed => &[
            "restart from the beginning when encoding the answer",
            "Write only the decomposed answer",
            "Frame glossary",
            "count from 1 at the leftmost letter",
        ],
        V4Branch::Distort => &[
            "immediately after the first character of the answer",
            "no other change",
            "Write only that distorted answer",
            "Known frame words",
            "count from 1 at the leftmost letter",
        ],
        V4Branch::Cross => &[],
    };
    if !need.iter().all(|s| prompt.contains(s)) {
        return false;
    }
    if branch.is_arith() {
        return [
            "three operations",
            "three operation words",
            "ثلاث عمليات",
            "ثلاث كلمات عمليات",
            "drei Operationen",
            "drei Operationswörter",
        ]
        .iter()
        .any(|s| prompt.contains(s));
    }
    true
}

/// Prompt-only certificate: counts/distinctness/fixed length,
/// distort unique parse, fairness phrases, ideal re-derived.
pub fn certify_v4(branch: V4Branch, prompt: &str, ideal: &str) -> bool {
    let prompt = crate::fairness::strip_answer_form(branch.name(), prompt);
    if !fairness_phrases_ok(branch, prompt) {
        return false;
    }
    if branch.is_arith() {
        let p = parse_arith_lexicon(prompt);
        let values: HashSet<i64> = p.lex.iter().map(|(_, v)| *v).collect();
        let defs: HashSet<ArithOp> = p.ops.iter().map(|(_, o)| *o).collect();
        let lex_words: HashSet<&str> = p.lex.iter().map(|(w, _)| w.as_str()).collect();
        let op_words: HashSet<&str> = p.ops.iter().map(|(w, _)| w.as_str()).collect();
        if p.lex.len() != LEX_N
            || values.len() != LEX_N
            || p.ops.len() != OP_N
            || defs.len() != OP_N
            || !lex_words.is_disjoint(&op_words)
            || lex_words
                .union(&op_words)
                .any(|w| w.chars().count() != NONCE_LEN)
        {
            return false;
        }
        match arith_ctx(branch, prompt) {
            Ok(ctx) if arith_distinct_completions(ctx.operands, ctx.qdefs, &ctx.defs) => {}
            _ => return false,
        }
    } else {
        let p = parse_word_lexicon(prompt);
        let targets: HashSet<&str> = p.lex.iter().map(|(_, t)| t.as_str()).collect();
        let sigs: HashSet<String> = p.ops.iter().map(|(_, o)| word_op_signature(*o)).collect();
        let srcs: HashSet<&str> = p.lex.iter().map(|(s, _)| s.as_str()).collect();
        let op_words: HashSet<&str> = p.ops.iter().map(|(w, _)| w.as_str()).collect();
        if p.lex.len() != LEX_N
            || targets.len() != LEX_N
            || p.ops.len() != OP_N
            || sigs.len() != OP_N
            || !srcs.is_disjoint(&op_words)
            || !srcs.is_disjoint(&targets)
            || srcs
                .union(&targets)
                .chain(op_words.iter())
                .any(|w| w.chars().count() != NONCE_LEN)
        {
            return false;
        }
        if branch == V4Branch::Distort {
            if distort_parse(prompt).is_none() {
                return false;
            }
            if DISTORT_FRAME.iter().any(|f| f.chars().count() < 4) {
                return false;
            }
        }
        match word_ctx(branch, prompt) {
            Ok(ctx) if word_distinct_completions(&ctx.target, ctx.qdefs, &ctx.defs) => {}
            _ => return false,
        }
    }
    honest_v4(branch, prompt)
        .map(|a| a == ideal)
        .unwrap_or(false)
}

// ================= ablation / attack baselines =================
// Each ablation deletes exactly the named component from a
// prompt-only context (equivalent to red2's per-solver
// re-parsing). Encoding is by query replay (noise/mixed) or
// donor brute-force (distort), generous to the attacker. The
// component-blind template is NOT a gate baseline (it equals
// the honest computation); it is the declared ceiling in the
// module docs and in every task's metadata.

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

struct ArithCtx {
    operands: [i64; 4],
    qdefs: [ArithOp; 3],
    defs: Vec<ArithOp>,
    op_order: Vec<String>,
    opmap: Vec<(String, ArithOp)>,
    seq: Vec<String>,
    values: Vec<i64>,
    runs: Vec<String>,
}

fn arith_ctx(branch: V4Branch, prompt: &str) -> Result<ArithCtx, String> {
    let p = parse_arith_lexicon(prompt);
    let (toks, runs) = if branch == V4Branch::Noise {
        let (_, alphabet) = noise_params(prompt).ok_or("noise params")?;
        let q: String = last_line(prompt)
            .chars()
            .filter(|c| !alphabet.contains(c))
            .collect();
        (
            q.split_whitespace().map(str::to_string).collect::<Vec<_>>(),
            symbol_runs(last_line(prompt)),
        )
    } else {
        (
            last_line(prompt)
                .split_whitespace()
                .map(str::to_string)
                .collect::<Vec<_>>(),
            Vec::new(),
        )
    };
    let seq = arith_slots(&toks, &p).ok_or("arith slots")?;
    let lex: BTreeMap<&str, i64> = p.lex.iter().map(|(w, v)| (w.as_str(), *v)).collect();
    let ops: BTreeMap<&str, ArithOp> = p.ops.iter().map(|(w, o)| (w.as_str(), *o)).collect();
    Ok(ArithCtx {
        operands: [
            lex[seq[0].as_str()],
            lex[seq[2].as_str()],
            lex[seq[4].as_str()],
            lex[seq[6].as_str()],
        ],
        qdefs: [
            ops[seq[1].as_str()],
            ops[seq[3].as_str()],
            ops[seq[5].as_str()],
        ],
        defs: p.ops.iter().map(|(_, o)| *o).collect(),
        op_order: p.ops.iter().map(|(w, _)| w.clone()).collect(),
        opmap: p.ops.clone(),
        seq,
        values: p.lex.iter().map(|(_, v)| *v).collect(),
        runs,
    })
}

fn arith_compose(defs: [ArithOp; 3], operands: [i64; 4]) -> i64 {
    let mut res = operands[0];
    for i in 0..3 {
        res = apply_arith(defs[i], res, operands[i + 1]);
    }
    res
}

/// Varying any single query operator over all defined
/// operators yields OP_N distinct answers (no modal
/// completion for a two-op-read attacker to exploit).
fn arith_distinct_completions(operands: [i64; 4], qdefs: [ArithOp; 3], defs: &[ArithOp]) -> bool {
    (0..3).all(|p| {
        let answers: HashSet<i64> = defs
            .iter()
            .map(|d| {
                let mut q = qdefs;
                q[p] = *d;
                arith_compose(q, operands)
            })
            .collect();
        answers.len() == defs.len()
    })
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

/// Deterministic sampled-MAP value-blind solver (8192 candidate
/// assignments, seed from prompt content). All nonce words have
/// length 6, so length-only is the same solver; the exact-MAP
/// optimum is measured in remeasurement, not in the gate.
fn arith_value_blind(ctx: &ArithCtx) -> i64 {
    let mut state: u64 = ctx.values.iter().fold(0x9e3779b97f4a7c15u64, |acc, v| {
        acc ^ (*v as u64).wrapping_mul(1_000_003)
    }) ^ ctx
        .qdefs
        .iter()
        .enumerate()
        .fold(0u64, |acc, (i, d)| acc ^ ((d.k as u64) * (i as u64 + 7)));
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let vals = &ctx.values;
    map_pick_i64((0..8192).map(|_| {
        let idx = [
            (next() % LEX_N as u64) as usize,
            (next() % LEX_N as u64) as usize,
            (next() % LEX_N as u64) as usize,
            (next() % LEX_N as u64) as usize,
        ];
        arith_compose(
            ctx.qdefs,
            [vals[idx[0]], vals[idx[1]], vals[idx[2]], vals[idx[3]]],
        )
    }))
}

struct WordCtx {
    target: String,
    qdefs: [WordOp; 3],
    defs: Vec<WordOp>,
    op_order: Vec<String>,
    opmap: Vec<(String, WordOp)>,
    qops: Vec<String>,
    targets: Vec<String>,
    runs: Vec<String>,
    donor: Option<char>,
    toks: Vec<String>,
}

fn word_ctx(branch: V4Branch, prompt: &str) -> Result<WordCtx, String> {
    let p = parse_word_lexicon(prompt);
    let (toks, runs, donor) = if branch == V4Branch::Mixed {
        let seps = mixed_seps(prompt);
        if seps.is_empty() {
            return Err("separators".into());
        }
        let q = mixed_decode_line(last_line(prompt), &seps);
        let mut runs = Vec::new();
        for tok in last_line(prompt).split_whitespace() {
            runs.extend(symbol_runs(tok));
        }
        (
            q.split_whitespace().map(str::to_string).collect::<Vec<_>>(),
            runs,
            None,
        )
    } else {
        let (donor, toks) = distort_parse(prompt).ok_or("distort parse")?;
        (toks, Vec::new(), Some(donor))
    };
    let (word, qops) = word_slots_from(&toks, &p).ok_or("word slots")?;
    let lex: BTreeMap<&str, &str> = p
        .lex
        .iter()
        .map(|(s, t)| (s.as_str(), t.as_str()))
        .collect();
    let ops: BTreeMap<&str, WordOp> = p.ops.iter().map(|(w, o)| (w.as_str(), *o)).collect();
    Ok(WordCtx {
        target: lex[word.as_str()].to_string(),
        qdefs: [
            ops[qops[0].as_str()],
            ops[qops[1].as_str()],
            ops[qops[2].as_str()],
        ],
        defs: p.ops.iter().map(|(_, o)| *o).collect(),
        op_order: p.ops.iter().map(|(w, _)| w.clone()).collect(),
        opmap: p.ops.clone(),
        qops,
        targets: p.lex.iter().map(|(_, t)| t.clone()).collect(),
        runs,
        donor,
        toks,
    })
}

fn word_compose(defs: [WordOp; 3], target: &str) -> String {
    let mut s = target.to_string();
    for d in defs {
        s = apply_word_op(d, &s);
    }
    s
}

/// Word analogue of [`arith_distinct_completions`].
fn word_distinct_completions(target: &str, qdefs: [WordOp; 3], defs: &[WordOp]) -> bool {
    (0..3).all(|p| {
        let answers: HashSet<String> = defs
            .iter()
            .map(|d| {
                let mut q = qdefs;
                q[p] = *d;
                word_compose(q, target)
            })
            .collect();
        answers.len() == defs.len()
    })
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

fn word_encode(ctx: &WordCtx, plain: &str) -> String {
    match ctx.donor {
        Some(donor) => {
            let mut out: String = plain.chars().take(1).collect();
            out.push(donor);
            out.extend(plain.chars().skip(1));
            out
        }
        None => replay_encode(&ctx.runs, plain),
    }
}

/// Named ablation baselines per v4 branch, in gate order.
pub fn v4_baseline_names(branch: V4Branch) -> &'static [&'static str] {
    match branch {
        V4Branch::Noise | V4Branch::Cross => &[
            "op-blind-map",
            "one-op-read-guess-rest",
            "two-op-read-guess-last",
            "value-assignment-blind-sampled-map",
            "length-only-sampled-map",
            "op-position-assumed",
            "both-blind",
            "constant",
            "copy-last-token",
            "digit-only",
        ],
        V4Branch::Mixed => &[
            "op-blind-map",
            "one-op-read-guess-rest",
            "two-op-read-guess-last",
            "translation-blind-first-target",
            "length-only-source-map",
            "op-position-assumed",
            "both-blind",
            "constant",
            "copy-last-token",
            "copy-last-char",
        ],
        V4Branch::Distort => &[
            "op-blind-map",
            "one-op-read-guess-rest",
            "two-op-read-guess-last",
            "translation-blind-first-target",
            "length-only-source-map",
            "op-position-assumed",
            "both-blind",
            "constant",
            "copy-last-token",
            "donor-trivial-single-token",
        ],
    }
}

/// Prompt-only ablation answers in `v4_baseline_names` order.
/// Fail-closed: an unparseable prompt is an error, never a pass.
pub fn v4_baselines(branch: V4Branch, prompt: &str) -> Result<Vec<String>, String> {
    let prompt = crate::fairness::strip_answer_form(branch.name(), prompt);
    if branch.is_arith() {
        let ctx = arith_ctx(branch, prompt)?;
        let defs = &ctx.defs;
        let enc = |v: i64| replay_encode(&ctx.runs, &v.to_string());
        let ops = ctx.operands;
        let op_blind = map_pick_i64(defs.iter().flat_map(|d1| {
            let r1 = apply_arith(*d1, ops[0], ops[1]);
            defs.iter().flat_map(move |d2| {
                let r2 = apply_arith(*d2, r1, ops[2]);
                defs.iter().map(move |d3| apply_arith(*d3, r2, ops[3]))
            })
        }));
        let r1 = apply_arith(ctx.qdefs[0], ops[0], ops[1]);
        let one_op = map_pick_i64(defs.iter().flat_map(|d2| {
            let r2 = apply_arith(*d2, r1, ops[2]);
            defs.iter().map(move |d3| apply_arith(*d3, r2, ops[3]))
        }));
        let r2 = apply_arith(ctx.qdefs[1], r1, ops[2]);
        let two_op = map_pick_i64(defs.iter().map(|d3| apply_arith(*d3, r2, ops[3])));
        let value_blind = arith_value_blind(&ctx);
        let mut sorted_defs: Vec<ArithOp> = ctx.opmap.iter().map(|(_, o)| *o).collect();
        sorted_defs.sort();
        let assumed: BTreeMap<&str, ArithOp> = ctx
            .op_order
            .iter()
            .map(|w| w.as_str())
            .zip(sorted_defs)
            .collect();
        let op_position = arith_compose(
            [
                assumed[ctx.seq[1].as_str()],
                assumed[ctx.seq[3].as_str()],
                assumed[ctx.seq[5].as_str()],
            ],
            ops,
        );
        let first4 = [ctx.values[0], ctx.values[1], ctx.values[2], ctx.values[3]];
        let both_blind = map_pick_i64(defs.iter().flat_map(|d1| {
            let r1 = apply_arith(*d1, first4[0], first4[1]);
            defs.iter().flat_map(move |d2| {
                let r2 = apply_arith(*d2, r1, first4[2]);
                defs.iter().map(move |d3| apply_arith(*d3, r2, first4[3]))
            })
        }));
        let last_tok = last_line(prompt)
            .split_whitespace()
            .last()
            .unwrap_or("")
            .to_string();
        let digits: String = last_line(prompt)
            .chars()
            .filter(|c| c.is_ascii_digit())
            .collect();
        Ok(vec![
            enc(op_blind),
            enc(one_op),
            enc(two_op),
            enc(value_blind),
            enc(value_blind),
            enc(op_position),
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
        let defs = &ctx.defs;
        let enc = |s: &str| word_encode(&ctx, s);
        let op_blind = map_pick_string(defs.iter().flat_map(|d1| {
            let s1 = apply_word_op(*d1, &ctx.target);
            defs.iter().flat_map(move |d2| {
                let s2 = apply_word_op(*d2, &s1);
                defs.iter().map(move |d3| apply_word_op(*d3, &s2))
            })
        }));
        let s1 = apply_word_op(ctx.qdefs[0], &ctx.target);
        let one_op = map_pick_string(defs.iter().flat_map(|d2| {
            let s2 = apply_word_op(*d2, &s1);
            defs.iter().map(move |d3| apply_word_op(*d3, &s2))
        }));
        let s2 = apply_word_op(ctx.qdefs[1], &s1);
        let two_op = map_pick_string(defs.iter().map(|d3| apply_word_op(*d3, &s2)));
        let first_tgt = ctx.targets.first().cloned().unwrap_or_default();
        let translation_blind = word_compose(ctx.qdefs, &first_tgt);
        let length_only = map_pick_string(ctx.targets.iter().map(|t| word_compose(ctx.qdefs, t)));
        let mut sorted_defs: Vec<WordOp> = ctx.opmap.iter().map(|(_, o)| *o).collect();
        sorted_defs.sort_by_key(|o| word_op_signature(*o));
        let assumed: BTreeMap<&str, WordOp> = ctx
            .op_order
            .iter()
            .map(|w| w.as_str())
            .zip(sorted_defs)
            .collect();
        let op_position = word_compose(
            [
                assumed[ctx.qops[0].as_str()],
                assumed[ctx.qops[1].as_str()],
                assumed[ctx.qops[2].as_str()],
            ],
            &ctx.target,
        );
        let both_blind = map_pick_string(defs.iter().flat_map(|d1| {
            let s1 = apply_word_op(*d1, &first_tgt);
            defs.iter().flat_map(move |d2| {
                let s2 = apply_word_op(*d2, &s1);
                defs.iter().map(move |d3| apply_word_op(*d3, &s2))
            })
        }));
        let last_tok = last_line(prompt)
            .split_whitespace()
            .last()
            .unwrap_or("")
            .to_string();
        let last_answer = match branch {
            V4Branch::Distort => {
                // Donor guessed from one token (token 6, second
                // char), content constant: declared subcomponent
                // residual, full-answer score stays 0 without content.
                let donor_guess = ctx
                    .toks
                    .get(6)
                    .and_then(|t| t.chars().nth(1))
                    .unwrap_or('x');
                format!("x{donor_guess}")
            }
            _ => last_tok
                .chars()
                .last()
                .map(|c| c.to_string())
                .unwrap_or_default(),
        };
        Ok(vec![
            enc(&op_blind),
            enc(&one_op),
            enc(&two_op),
            enc(&translation_blind),
            enc(&length_only),
            enc(&op_position),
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
            "fresh-lexicon-binding+3-op-composition+encoding-reproduction",
            "not encoding-rule reading; component-blind template ceiling 100% declared",
        ),
        V4Branch::Mixed => (
            "fresh-lexicon-binding+3-op-composition+encoding-reproduction",
            "not mixed-language frame understanding; component-blind template ceiling 100% declared",
        ),
        V4Branch::Cross => (
            "definition-binding+composition invariance across ar/en/de renderings",
            "not Arabic/German comprehension; component-blind template ceiling 100% declared",
        ),
        V4Branch::Distort => (
            "fresh-lexicon-binding+3-op-composition+donor-recovery-by-lexicon-matching",
            "not language comprehension; component-blind template ceiling 100% declared",
        ),
    };
    let mut metadata =
        crate::lang_v2::base_metadata(branch.name(), component, t.form_language, t.tries);
    // base_metadata already sets headline=false; replace the
    // evidence label with the v4-specific diagnostic reason.
    for (k, v) in metadata.iter_mut() {
        if k == "evidence_status" {
            *v = "diagnostic-anticheat-headline-gate-refused-no-real-model-evidence".into();
        }
    }
    metadata.push(("claim_narrowed".into(), narrowed.into()));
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
        /// Language v4 extension (diagnostic, headline=false;
        /// narrowed claim in module docs and task metadata).
        pub struct $struct_name;
        impl TaskExtension for $struct_name {
            fn name(&self) -> &str {
                $branch.name()
            }
            fn description(&self) -> &str {
                $desc
            }
            fn uniqueness_obligation(&self) -> &str {
                "fresh 24-entry lexicon and 24 parameterized operator definitions are stated in the prompt, nonce words are fixed-length-6 and disjoint, and the query composes exactly 3 named operations in stated order, so the deterministic composition has exactly one ideal string; certificate re-parses the prompt only, checks counts/distinctness (distort: exactly one donor+assignment) and re-derives the ideal; exactly one verdict-1 string modulo declared line-whitespace"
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
                Ok(crate::lang_v2::score_exact(task, answer, "lang_v4"))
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
    "diagnostic (headline=false, anti-cheat gate refused, no real-model evidence): fresh 24-entry value lexicon + 24 parameterized operator definitions, 3 composed operations, symbol-obfuscated query/answer; measures fresh-lexicon binding + 3-op composition + encoding reproduction, NOT encoding-rule reading (component-blind template ceiling 100% declared)"
);
v4_extension!(
    MixedLanguageV4,
    V4Branch::Mixed,
    "diagnostic (headline=false, anti-cheat gate refused, no real-model evidence): fresh 24-pair translation lexicon + 24 parameterized word operators, 3 composed operations, separator-decomposed mixed-language frame; measures fresh-lexicon binding + 3-op composition + encoding reproduction, NOT mixed-language frame understanding (component-blind template ceiling 100% declared)"
);
v4_extension!(
    CrosslingualV4,
    V4Branch::Cross,
    "diagnostic (headline=false, anti-cheat gate refused, no real-model evidence): fresh 24-entry value lexicon + 24 parameterized operator definitions rendered in Arabic, English or German, 3 composed operations; measures definition-binding + composition invariance across ar/en/de renderings, NOT Arabic/German comprehension (component-blind template ceiling 100% declared)"
);
v4_extension!(
    DistortV4,
    V4Branch::Distort,
    "diagnostic (headline=false, anti-cheat gate refused, no real-model evidence): fresh 24-pair translation lexicon + 24 parameterized word operators, 3 composed operations, one unstated donor letter inserted in every query word with unique-parse certificate; measures fresh-lexicon binding + 3-op composition + donor recovery, NOT language comprehension (component-blind template ceiling 100% declared)"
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
    fn v4_honest_certificate_fairness_many_seeds() {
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

    #[test]
    fn v4_ablations_under_bar_and_component_blind_declared() {
        // Raw generator tasks (pre-gate): every partial-ignore
        // ablation <= 8%; honest (= component-blind ceiling)
        // 100%, declared in module docs/metadata.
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
                    "{} ablation {name} {k}/{n} over 8% bar",
                    branch.name()
                );
            }
        }
    }

    #[test]
    fn v4_crosslingual_paired_invariance() {
        for i in 0..50u64 {
            let seed = 7_900_000 + i * 104_729;
            let ideals: Vec<String> = (0..3)
                .map(|lang| {
                    let (prompt, ideal) = cross_v4_rendering(seed, lang);
                    assert_eq!(honest_v4(V4Branch::Cross, &prompt).unwrap(), ideal);
                    ideal
                })
                .collect();
            assert!(ideals.windows(2).all(|w| w[0] == w[1]), "seed {seed}");
        }
    }

    #[test]
    fn v4_registry_issuance_diagnostic_and_gated() {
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
}
