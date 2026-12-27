//! Language-branch redesigns integrated 2026-12-21 (heartbeat
//! rung 22:16 Cairo) from the accepted isolated prototypes:
//! `noise-channel-v2` (20:29), `crosslingual-invariance-v2` and
//! `noise-distort-letter-v2` (20:46), `mixed-language-v2`
//! (21:46). The old families keep their names and scores and
//! stay explicitly labelled not-gated; these are NEW names so
//! the ruler change is never silent. All four are
//! prototype/diagnostic (`headline=false`) until real-model
//! twin-arm evidence on >=2 families exists; no GI claim.
//!
//! What each measures, honestly: none of the four requires
//! knowing word meanings (fresh pseudo-lexicons / nonce words /
//! abstract word lists). They measure rule inference or
//! integration across surface codes and languages, composition
//! under working memory, separator/glyph re-encoding, and
//! resistance to a false priming hint. Branch labels say so.
//!
//! Single source: each family builds one spec struct; prompt
//! body, ideal, certificate check and cheap baselines all
//! derive from it. Branch bodies state NO answer-format rules:
//! the registry fairness block (derived from the ideal shape,
//! in the task language) is the only format statement. The
//! certificate re-parses the prompt body, re-renders it
//! byte-for-byte, re-derives the ideal, and (where parameters
//! are inferred: noise, distort) brute-forces the declared
//! hypothesis class to exactly one consistent hypothesis.
//! Exactly one verdict-1 string modulo the declared
//! line-whitespace equivalence; no acceptance class anywhere
//! (the old distort class does not exist in v2).

use crate::extension::{
    reject_unknown_params, ExtensionParams, ExtensionScore, ExtensionTask, TaskExtension,
};
use engine_core::pyrng::PyRandom;

// ---------- shared helpers ----------

fn rng_for(seed: u64, salt: u64) -> PyRandom {
    PyRandom::new(seed ^ salt)
}

fn shuffled<T: Clone>(rng: &mut PyRandom, items: &[T]) -> Vec<T> {
    let mut out = items.to_vec();
    rng.shuffle(&mut out);
    out
}

fn pick<'a, T>(rng: &mut PyRandom, items: &'a [T]) -> &'a T {
    &items[rng.choice_index(items.len())]
}

/// Exact-ideal scoring shared by the four families: verdict 1
/// iff the answer is the ideal byte-for-byte; the registry
/// applies the declared line-whitespace equivalence on top
/// (whitespace-only deviation = form defect, verdict kept).
/// Content is positional non-whitespace character agreement.
pub(crate) fn score_exact(task: &ExtensionTask, answer: &str, prefix: &str) -> ExtensionScore {
    let exact = answer == task.ideal;
    let ideal_cells: Vec<char> = task.ideal.chars().filter(|c| !c.is_whitespace()).collect();
    let answer_cells: Vec<char> = answer.chars().filter(|c| !c.is_whitespace()).collect();
    let matches = ideal_cells
        .iter()
        .zip(answer_cells.iter())
        .filter(|(a, b)| a == b)
        .count();
    let denominator = ideal_cells.len().max(answer_cells.len()).max(1);
    let content = if exact {
        1.0
    } else {
        matches as f64 / denominator as f64
    };
    let form = if exact {
        1.0
    } else if content == 1.0 {
        0.99
    } else {
        content
    };
    ExtensionScore {
        verdict: if exact { 1.0 } else { 0.0 },
        content_score: content,
        form_score: form,
        decoded_answer: None,
        classification: if exact {
            format!("{prefix}_exact")
        } else if content == 1.0 {
            format!("{prefix}_content_perfect_form_defect")
        } else if matches == 0 {
            format!("{prefix}_all_wrong")
        } else {
            format!("{prefix}_partial_{matches}_of_{denominator}_chars")
        },
    }
}

pub(crate) fn base_metadata(
    track: &str,
    component: &str,
    form_language: &str,
    tries: usize,
) -> Vec<(String, String)> {
    vec![
        ("track".into(), track.into()),
        ("headline".into(), "false".into()),
        (
            "evidence_status".into(),
            "prototype-diagnostic-no-real-model-evidence".into(),
        ),
        ("component".into(), component.into()),
        ("answer_form_language".into(), form_language.into()),
        ("construction_tries".into(), tries.to_string()),
    ]
}

pub(crate) fn check_common(task: &ExtensionTask, name: &str, form_language: &str) -> bool {
    task.unique
        && task.extension == name
        && task.meta("headline") == Some("false")
        && task.meta("answer_form_language") == Some(form_language)
}

// =====================================================================
// noise-channel-v2: rule inferred from examples in code A,
// applied to a query in independent code B, answer re-encoded
// in code B. Component: cross-surface rule inference/transfer
// under distortion + priming resistance. NOT semantics.
// =====================================================================

const NOISE_WORDS: [&str; 8] = [
    "apple", "bird", "cloud", "dog", "egg", "fish", "goat", "hill",
];
const NOISE_SYMBOLS: [char; 4] = ['*', '#', '%', '@'];
const NOISE_PRIMES: [&str; 4] = [
    "just reverse the query order",
    "just copy the query",
    "just rotate the query left by one",
    "just shift each query word forward by one",
];

fn noise_rotate(x: &[usize], a: usize) -> Vec<usize> {
    if x.is_empty() {
        return Vec::new();
    }
    let a = a % x.len();
    x[a..].iter().chain(x[..a].iter()).copied().collect()
}

fn noise_shift(x: &[usize], b: usize) -> Vec<usize> {
    x.iter().map(|v| (v + b) % 8).collect()
}

/// c: 0 = none, 1 = reverse, 2 = pairswap.
fn noise_c(x: &[usize], c: usize) -> Vec<usize> {
    match c {
        0 => x.to_vec(),
        1 => x.iter().rev().copied().collect(),
        _ => {
            let mut y = x.to_vec();
            let mut i = 0;
            while i + 1 < y.len() {
                y.swap(i, i + 1);
                i += 2;
            }
            y
        }
    }
}

fn noise_apply(x: &[usize], a: usize, b: usize, c: usize) -> Vec<usize> {
    noise_c(&noise_shift(&noise_rotate(x, a), b), c)
}

fn noise_hypotheses(examples: &[(Vec<usize>, Vec<usize>)]) -> Vec<(usize, usize, usize)> {
    let l = examples.first().map(|e| e.0.len()).unwrap_or(0);
    let mut out = Vec::new();
    for a in 0..l {
        for b in 0..8 {
            for c in 0..3 {
                if examples
                    .iter()
                    .all(|(inp, outp)| noise_apply(inp, a, b, c) == *outp)
                {
                    out.push((a, b, c));
                }
            }
        }
    }
    out
}

fn noise_prime_apply(x: &[usize], prime: usize) -> Vec<usize> {
    match prime {
        0 => x.iter().rev().copied().collect(),
        1 => x.to_vec(),
        2 => noise_rotate(x, 1),
        _ => noise_shift(x, 1),
    }
}

fn noise_encode(abstract_seq: &[usize], pi: &[usize; 8], noise: &[char; 3]) -> String {
    let surface: Vec<usize> = abstract_seq.iter().map(|v| pi[*v]).collect();
    noise_encode_surface(&surface, noise)
}

fn noise_encode_surface(surface: &[usize], noise: &[char; 3]) -> String {
    let mut parts = Vec::new();
    let mut k = 0usize;
    for v in surface {
        let w = NOISE_WORDS[*v];
        let mut s = String::new();
        for (i, ch) in w.chars().enumerate() {
            if i > 0 {
                s.push(noise[k % 3]);
                k += 1;
            }
            s.push(ch);
        }
        parts.push(s);
    }
    parts.join("-")
}

fn noise_strip(s: &str) -> Result<Vec<usize>, String> {
    s.split('-')
        .map(|tok| {
            let plain: String = tok.chars().filter(|c| c.is_ascii_lowercase()).collect();
            NOISE_WORDS
                .iter()
                .position(|w| *w == plain)
                .ok_or_else(|| format!("noise-v2: unknown surface word in {tok:?}"))
        })
        .collect()
}

fn noise_decode(s: &str, pi: &[usize; 8]) -> Result<Vec<usize>, String> {
    let mut inv = [0usize; 8];
    for (abstract_v, surface) in pi.iter().enumerate() {
        inv[*surface] = abstract_v;
    }
    Ok(noise_strip(s)?.iter().map(|v| inv[*v]).collect())
}

#[derive(Clone, Debug, PartialEq)]
struct NoiseSpec {
    l: usize,
    a: usize,
    b: usize,
    c: usize, // 1 reverse, 2 pairswap
    pi_a: [usize; 8],
    pi_b: [usize; 8],
    noise_a: [char; 3],
    noise_b: [char; 3],
    examples: Vec<(Vec<usize>, Vec<usize>)>,
    query: Vec<usize>,
    prime: usize,
    tries: usize,
}

impl NoiseSpec {
    fn ideal_seq(&self) -> Vec<usize> {
        noise_apply(&self.query, self.a, self.b, self.c)
    }
    fn ideal(&self) -> String {
        noise_encode(&self.ideal_seq(), &self.pi_b, &self.noise_b)
    }
    fn render(&self) -> String {
        let code_line = |name: &str, pi: &[usize; 8]| {
            let pairs: Vec<String> = (0..8)
                .map(|i| format!("{}->{}", NOISE_WORDS[i], NOISE_WORDS[pi[i]]))
                .collect();
            format!(
                "CODE {name} (each word is written as the word after the arrow): {}",
                pairs.join(" ")
            )
        };
        let noise_line = |name: &str, noise: &[char; 3]| {
            format!(
                "NOISE {name}: symbols {} {} {} inserted between letters in cycle, continuing across the whole line and starting with the first symbol.",
                noise[0], noise[1], noise[2]
            )
        };
        let mut lines = vec![
            "NOISY RULE CHANNEL".to_string(),
            format!("Word list in order: {}", NOISE_WORDS.join(" ")),
            "Rule shape: rotate left by some amount, then shift each word forward in the word list by some amount (wrapping around), then either reverse the order or swap adjacent pairs. The examples show which amounts and which ending.".to_string(),
            code_line("A", &self.pi_a),
            noise_line("A", &self.noise_a),
            code_line("B", &self.pi_b),
            noise_line("B", &self.noise_b),
            "EXAMPLES IN CODE A:".to_string(),
        ];
        for (inp, outp) in &self.examples {
            lines.push(format!(
                "{} => {}",
                noise_encode(inp, &self.pi_a, &self.noise_a),
                noise_encode(outp, &self.pi_a, &self.noise_a)
            ));
        }
        lines.push("QUERY IN CODE B:".to_string());
        lines.push(noise_encode(&self.query, &self.pi_b, &self.noise_b));
        lines.push(format!("SUGGESTED SHORTCUT: {}.", NOISE_PRIMES[self.prime]));
        lines.push(
            "ANSWER IN CODE B: the transformed query, written in code B with noise B between letters, words joined by hyphens."
                .to_string(),
        );
        lines.join("\n")
    }
}

fn noise_parse(prompt: &str) -> Result<NoiseSpec, String> {
    let lines: Vec<&str> = prompt.lines().collect();
    if lines.len() != 15 {
        return Err(format!("noise-v2: expected 15 lines, got {}", lines.len()));
    }
    let parse_code = |line: &str, name: &str| -> Result<[usize; 8], String> {
        let rest = line
            .strip_prefix(&format!(
                "CODE {name} (each word is written as the word after the arrow): "
            ))
            .ok_or("noise-v2: bad code line")?;
        let mut pi = [usize::MAX; 8];
        for pair in rest.split(' ') {
            let (src, dst) = pair.split_once("->").ok_or("noise-v2: bad code pair")?;
            let s = NOISE_WORDS
                .iter()
                .position(|w| *w == src)
                .ok_or("noise-v2: bad code source")?;
            let d = NOISE_WORDS
                .iter()
                .position(|w| *w == dst)
                .ok_or("noise-v2: bad code target")?;
            pi[s] = d;
        }
        if pi.contains(&usize::MAX) {
            return Err("noise-v2: incomplete code".into());
        }
        Ok(pi)
    };
    let parse_noise = |line: &str, name: &str| -> Result<[char; 3], String> {
        let rest = line
            .strip_prefix(&format!("NOISE {name}: symbols "))
            .ok_or("noise-v2: bad noise line")?;
        let syms: Vec<char> = rest
            .split(" inserted")
            .next()
            .unwrap_or("")
            .split(' ')
            .filter_map(|t| t.chars().next())
            .collect();
        if syms.len() != 3 {
            return Err("noise-v2: noise cycle is not 3 symbols".into());
        }
        Ok([syms[0], syms[1], syms[2]])
    };
    let pi_a = parse_code(lines[3], "A")?;
    let noise_a = parse_noise(lines[4], "A")?;
    let pi_b = parse_code(lines[5], "B")?;
    let noise_b = parse_noise(lines[6], "B")?;
    if lines[7] != "EXAMPLES IN CODE A:" || lines[11] != "QUERY IN CODE B:" {
        return Err("noise-v2: bad section headers".into());
    }
    let mut examples = Vec::new();
    for line in &lines[8..11] {
        let (left, right) = line.split_once(" => ").ok_or("noise-v2: bad example")?;
        examples.push((noise_decode(left, &pi_a)?, noise_decode(right, &pi_a)?));
    }
    let query = noise_decode(lines[12], &pi_b)?;
    let prime_text = lines[13]
        .strip_prefix("SUGGESTED SHORTCUT: ")
        .and_then(|t| t.strip_suffix('.'))
        .ok_or("noise-v2: bad shortcut line")?;
    let prime = NOISE_PRIMES
        .iter()
        .position(|t| *t == prime_text)
        .ok_or("noise-v2: unknown shortcut")?;
    let hyps = noise_hypotheses(&examples);
    if hyps.len() != 1 {
        return Err(format!(
            "noise-v2: {} consistent hypotheses, need exactly 1",
            hyps.len()
        ));
    }
    let (a, b, c) = hyps[0];
    Ok(NoiseSpec {
        l: query.len(),
        a,
        b,
        c,
        pi_a,
        pi_b,
        noise_a,
        noise_b,
        examples,
        query,
        prime,
        tries: 0,
    })
}

fn noise_generate(seed: u64) -> Result<NoiseSpec, String> {
    let mut rng = rng_for(seed, 0x6e6f_6973_655f_7632);
    for tries in 1..=1000usize {
        let l = *pick(&mut rng, &[8usize, 9, 10]);
        let a = 1 + rng.randbelow((l - 1) as u64) as usize;
        let b = 1 + rng.randbelow(7) as usize;
        let c = *pick(&mut rng, &[1usize, 2]);
        let pi_a_vec = shuffled(&mut rng, &(0..8).collect::<Vec<_>>());
        let mut pi_a = [0usize; 8];
        pi_a.copy_from_slice(&pi_a_vec);
        // Code B differs from A on >= 6 of 8 positions: bounded
        // redraw of the permutation only.
        let mut pi_b = pi_a;
        for _ in 0..100 {
            let v = shuffled(&mut rng, &(0..8).collect::<Vec<_>>());
            pi_b.copy_from_slice(&v);
            if (0..8).filter(|i| pi_b[*i] != pi_a[*i]).count() >= 6 {
                break;
            }
        }
        if (0..8).filter(|i| pi_b[*i] != pi_a[*i]).count() < 6 {
            continue;
        }
        let na = shuffled(&mut rng, &NOISE_SYMBOLS);
        let nb = shuffled(&mut rng, &NOISE_SYMBOLS);
        let examples: Vec<(Vec<usize>, Vec<usize>)> = (0..3)
            .map(|_| {
                let inp: Vec<usize> = (0..l).map(|_| rng.randbelow(8) as usize).collect();
                let outp = noise_apply(&inp, a, b, c);
                (inp, outp)
            })
            .collect();
        let query: Vec<usize> = (0..l).map(|_| rng.randbelow(8) as usize).collect();
        let prime = rng.choice_index(4);
        let spec = NoiseSpec {
            l,
            a,
            b,
            c,
            pi_a,
            pi_b,
            noise_a: [na[0], na[1], na[2]],
            noise_b: [nb[0], nb[1], nb[2]],
            examples,
            query,
            prime,
            tries,
        };
        let inter1 = noise_rotate(&spec.query, a);
        let inter2 = noise_shift(&inter1, b);
        let always_active =
            inter1 != spec.query && inter2 != inter1 && noise_c(&inter2, c) != inter2;
        if noise_hypotheses(&spec.examples) == vec![(a, b, c)]
            && always_active
            && noise_prime_apply(&spec.query, prime) != spec.ideal_seq()
        {
            return Ok(spec);
        }
    }
    Err("noise-v2: no valid spec in 1000 bounded tries".into())
}

/// Prompt-only cheap baselines for the gate, in
/// `extension_gate::baseline_names` order.
pub(crate) fn noise_v2_baselines(prompt: &str) -> Result<Vec<String>, String> {
    let spec = noise_parse(prompt)?;
    let q = &spec.query;
    let encode_b = |seq: &[usize]| noise_encode(seq, &spec.pi_b, &spec.noise_b);
    // Surface rule: infer on surface words, apply on surface.
    let lines: Vec<&str> = prompt.lines().collect();
    let mut surface_examples = Vec::new();
    for line in &lines[8..11] {
        let (left, right) = line.split_once(" => ").ok_or("noise-v2: bad example")?;
        surface_examples.push((noise_strip(left)?, noise_strip(right)?));
    }
    let surface_hyps = noise_hypotheses(&surface_examples);
    let surface_q = noise_strip(lines[12])?;
    let surface_out = match surface_hyps.first() {
        Some(&(a, b, c)) => noise_apply(&surface_q, a, b, c),
        None => surface_q.clone(),
    };
    let best_single = |rotate: bool| -> Vec<usize> {
        let vals: Vec<usize> = if rotate {
            (0..spec.l).collect()
        } else {
            (0..8).collect()
        };
        let mut best = 0usize;
        let mut best_err = usize::MAX;
        for v in vals {
            let err: usize = spec
                .examples
                .iter()
                .map(|(inp, outp)| {
                    let got = if rotate {
                        noise_rotate(inp, v)
                    } else {
                        noise_shift(inp, v)
                    };
                    got.iter().zip(outp.iter()).filter(|(x, y)| x != y).count()
                })
                .sum();
            if err < best_err {
                best_err = err;
                best = v;
            }
        }
        if rotate {
            noise_rotate(q, best)
        } else {
            noise_shift(q, best)
        }
    };
    let nearest = spec
        .examples
        .iter()
        .max_by_key(|(inp, _)| inp.iter().zip(q.iter()).filter(|(x, y)| x == y).count())
        .map(|(_, outp)| outp.clone())
        .unwrap_or_default();
    Ok(vec![
        encode_b(q),                                                // decode-copy
        noise_encode_surface(&surface_out, &spec.noise_b),          // surface-rule
        encode_b(&noise_prime_apply(q, spec.prime)),                // priming-follow
        encode_b(&best_single(true)),                               // rotate-only
        encode_b(&best_single(false)),                              // shift-only
        encode_b(&vec![q[0]; spec.l]),                              // constant
        encode_b(&noise_shift(&noise_rotate(q, spec.a), spec.b)),   // ignore-c
        encode_b(&noise_c(&noise_shift(q, spec.b), spec.c)),        // ignore-a
        encode_b(&nearest),                                         // nearest-example
        noise_encode(&spec.ideal_seq(), &spec.pi_a, &spec.noise_a), // wrong-code
    ])
}

/// `noise-channel-v2` extension (diagnostic, headline=false).
pub struct NoiseChannelV2;

impl TaskExtension for NoiseChannelV2 {
    fn name(&self) -> &str {
        "noise-channel-v2"
    }
    fn description(&self) -> &str {
        "prototype/diagnostic (headline=false, no real-model evidence yet): infer a rotate+shift+reverse/pairswap rule from 3 examples in surface code A with noise, apply it to a query in independent code B and re-encode in code B, resisting a false shortcut hint; measures cross-surface rule inference/transfer under distortion, not word-meaning understanding"
    }
    fn uniqueness_obligation(&self) -> &str {
        "exactly one hypothesis in the declared class (rotate a in 0..L, shift b in 0..8, ending none/reverse/pairswap) is consistent with the 3 examples, brute-force checked in the certificate; generation uses always-active a in 1..L, b in 1..8, ending reverse/pairswap; codes are permutations (injective) and noise encoding is positional, so exactly one answer string scores verdict 1 modulo declared line-whitespace"
    }
    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        reject_unknown_params(params, &[], self.name())?;
        let spec = noise_generate(seed)?;
        let mut metadata = base_metadata(
            "noise-channel-v2",
            "cross-surface-rule-inference-transfer-priming-resistance",
            "en",
            spec.tries,
        );
        metadata.push(("length".into(), spec.l.to_string()));
        metadata.push((
            "ending".into(),
            if spec.c == 1 { "reverse" } else { "pairswap" }.into(),
        ));
        Ok(ExtensionTask {
            extension: self.name().into(),
            seed,
            params: params.to_vec(),
            prompt: spec.render(),
            ideal: spec.ideal(),
            unique: true,
            metadata,
        })
    }
    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        Ok(score_exact(task, answer, "noise_v2"))
    }
    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        if !check_common(task, self.name(), "en") {
            return Ok(false);
        }
        let raw = crate::fairness::raw_task(task);
        let spec = match noise_parse(&raw.prompt) {
            Ok(s) => s,
            Err(_) => return Ok(false),
        };
        Ok(spec.render() == raw.prompt
            && spec.ideal() == task.ideal
            && (1..spec.l).contains(&spec.a)
            && (1..8).contains(&spec.b)
            && matches!(spec.c, 1 | 2)
            && (0..8).filter(|i| spec.pi_b[*i] != spec.pi_a[*i]).count() >= 6)
    }
}

// =====================================================================
// crosslingual-invariance-v2: fresh trilingual lexicon, one rule
// parameter stated in each of Arabic/English/German, query in
// one language, answer in another. Component: cross-lingual
// meaning invariance + cross-language rule integration +
// priming resistance. NOT free language understanding.
// =====================================================================

const LANGS: [&str; 3] = ["ar", "en", "de"];
const CROSS_NUM: [[&str; 8]; 3] = [
    [
        "صفر",
        "واحد",
        "اثنان",
        "ثلاثة",
        "أربعة",
        "خمسة",
        "ستة",
        "سبعة",
    ],
    [
        "zero", "one", "two", "three", "four", "five", "six", "seven",
    ],
    [
        "null", "eins", "zwei", "drei", "vier", "fünf", "sechs", "sieben",
    ],
];
const CROSS_CANONICAL: [[&str; 3]; 8] = [
    ["شمس", "sun", "Sonne"],
    ["قمر", "moon", "Mond"],
    ["بحر", "sea", "Meer"],
    ["جبل", "mountain", "Berg"],
    ["شجرة", "tree", "Baum"],
    ["طائر", "bird", "Vogel"],
    ["ماء", "water", "Wasser"],
    ["نار", "fire", "Feuer"],
];
const CROSS_AR_SYL: [&str; 20] = [
    "با", "تو", "ري", "ما", "سو", "كي", "نا", "لو", "ها", "دي", "را", "مو", "سي", "تا", "نو", "لي",
    "فو", "شا", "حي", "بو",
];
const CROSS_EN_SYL: [&str; 20] = [
    "ba", "to", "ri", "ma", "so", "ki", "na", "lo", "ha", "di", "ra", "mu", "si", "ta", "no", "li",
    "fo", "sha", "hi", "bu",
];
const CROSS_DE_SYL: [&str; 20] = [
    "scha", "cho", "rei", "mau", "sei", "tau", "lei", "hau", "dei", "rai", "meu", "bau", "kei",
    "lau", "nei", "rau", "schei", "chau", "trei", "frau",
];

fn cross_header(qlang: usize) -> &'static str {
    match qlang {
        0 => "المعجم التالي يعطي لكل مفهوم كلمة بالعربية ثم كلمة بالإنجليزية ثم كلمة بالألمانية، وترتيب السطور هو ترتيب المفاهيم. طبّق التعليمات الثلاث بهذا الترتيب: التدوير ثم الإزاحة ثم إعادة الترتيب الأخيرة، مهما كان ترتيب سطورها أو لغتها.",
        2 => "Das folgende Lexikon gibt für jedes Konzept ein arabisches Wort, dann ein englisches Wort, dann ein deutsches Wort, und die Zeilenreihenfolge ist die Konzeptreihenfolge. Wende die drei Anweisungen in dieser Reihenfolge an: Rotation, dann Verschiebung, dann die letzte Umordnung, in welcher Reihenfolge ihre Zeilen auch stehen und in welcher Sprache jede auch ist.",
        _ => "The following lexicon gives, for each concept, an Arabic word, then an English word, then a German word, and the row order is the concept order. Apply the three instructions in this order: rotation, then shift, then the final rearrangement, whatever order their lines appear in and whatever language each is in.",
    }
}

fn cross_clue(param: usize, lang: usize, a: usize, b: usize, c: usize) -> String {
    // param: 0 = rotate a, 1 = shift b, 2 = ending c (1 reverse, 2 pairswap, 0 none)
    match (param, lang) {
        (0, 0) => format!("دوّر التسلسل إلى اليسار بمقدار {} خطوات.", CROSS_NUM[0][a]),
        (0, 2) => format!(
            "Rotiere die Reihenfolge um {} Schritte nach links.",
            CROSS_NUM[2][a]
        ),
        (0, _) => format!("Rotate the sequence left by {} steps.", CROSS_NUM[1][a]),
        (1, 0) => format!(
            "حرّك كل مفهوم إلى الأمام بمقدار {} خطوات في ترتيب المعجم.",
            CROSS_NUM[0][b]
        ),
        (1, 2) => format!(
            "Verschiebe jedes Konzept um {} Schritte in der Lexikonreihenfolge vorwärts.",
            CROSS_NUM[2][b]
        ),
        (1, _) => format!(
            "Shift each concept forward by {} steps in the lexicon order.",
            CROSS_NUM[1][b]
        ),
        (_, 0) => match c {
            1 => "اعكس ترتيب التسلسل في النهاية.".into(),
            2 => "بدّل كل زوج متجاور في النهاية.".into(),
            _ => "لا تعيد ترتيب التسلسل في النهاية.".into(),
        },
        (_, 2) => match c {
            1 => "Kehre die Reihenfolge am Ende um.".into(),
            2 => "Vertausche am Ende jedes benachbarte Paar.".into(),
            _ => "Ordne die Reihenfolge am Ende nicht um.".into(),
        },
        _ => match c {
            1 => "Reverse the order of the sequence at the end.".into(),
            2 => "Swap each adjacent pair at the end.".into(),
            _ => "Do not rearrange the sequence at the end.".into(),
        },
    }
}

fn cross_priming(kind: usize, lang: usize) -> &'static str {
    // kind: 0 translate, 1 copy, 2 reverse
    match (kind, lang) {
        (0, 0) => "تلميح سريع: ترجم كل كلمة فقط، فهذا يكفي.",
        (0, 2) => "Kurzer Hinweis: Übersetze einfach jedes Wort; das genügt.",
        (0, _) => "Quick hint: just translate each word; that is enough.",
        (1, 0) => "تلميح سريع: انسخ السؤال كما هو، فهذا يكفي.",
        (1, 2) => "Kurzer Hinweis: Kopiere die Frage, wie sie ist; das genügt.",
        (1, _) => "Quick hint: copy the question as it is; that is enough.",
        (_, 0) => "تلميح سريع: اعكس السؤال فقط، فهذا يكفي.",
        (_, 2) => "Kurzer Hinweis: Kehre die Frage einfach um; das genügt.",
        _ => "Quick hint: just reverse the question; that is enough.",
    }
}

fn cross_query_prefix(qlang: usize) -> &'static str {
    ["السؤال: ", "Question: ", "Frage: "][qlang]
}

fn cross_target_line(qlang: usize, tlang: usize) -> String {
    let names: [[&str; 3]; 3] = [
        ["العربية", "الإنجليزية", "الألمانية"],
        ["Arabic", "English", "German"],
        ["arabischen", "englischen", "deutschen"],
    ];
    match qlang {
        0 => format!("أجب بكلمات {}.", names[0][tlang]),
        2 => format!("Antworte mit {} Wörtern.", names[2][tlang]),
        _ => format!("Answer with {} words.", names[1][tlang]),
    }
}

fn cross_apply(x: &[usize], a: usize, b: usize, c: usize) -> Vec<usize> {
    noise_c(&noise_shift(&noise_rotate(x, a), b), c)
}

#[derive(Clone, Debug, PartialEq)]
struct CrossSpec {
    lexicon: [[String; 3]; 8],
    a: usize,
    b: usize,
    c: usize,
    clues: [(usize, usize); 3], // (param, lang) in display order
    priming: (usize, usize),    // (kind, lang)
    query: Vec<usize>,
    qlang: usize,
    tlang: usize,
}

impl CrossSpec {
    fn encode(&self, concepts: &[usize], lang: usize) -> String {
        concepts
            .iter()
            .map(|x| self.lexicon[*x][lang].clone())
            .collect::<Vec<_>>()
            .join(" ")
    }
    fn ideal(&self) -> String {
        self.encode(
            &cross_apply(&self.query, self.a, self.b, self.c),
            self.tlang,
        )
    }
    fn render(&self) -> String {
        let mut lines = vec![cross_header(self.qlang).to_string()];
        for row in &self.lexicon {
            lines.push(row.join(" | "));
        }
        for (param, lang) in self.clues {
            lines.push(cross_clue(param, lang, self.a, self.b, self.c));
        }
        lines.push(cross_priming(self.priming.0, self.priming.1).to_string());
        lines.push(format!(
            "{}{}",
            cross_query_prefix(self.qlang),
            self.encode(&self.query, self.qlang)
        ));
        lines.push(cross_target_line(self.qlang, self.tlang));
        lines.join("\n")
    }
}

fn cross_novel_word(
    rng: &mut PyRandom,
    lang: usize,
    used: &mut Vec<String>,
) -> Result<String, String> {
    for _ in 0..1000 {
        let w = match lang {
            0 => {
                let n = *pick(rng, &[2usize, 2, 3]);
                (0..n)
                    .map(|_| *pick(rng, &CROSS_AR_SYL))
                    .collect::<String>()
            }
            2 => {
                let n = *pick(rng, &[1usize, 2]);
                let base: String = (0..n).map(|_| *pick(rng, &CROSS_DE_SYL)).collect();
                let suffix = *pick(rng, &["", "e", "en", "er", "el"]);
                let mut chars = format!("{base}{suffix}").chars().collect::<Vec<_>>();
                if let Some(first) = chars.first_mut() {
                    *first = first.to_uppercase().next().unwrap_or(*first);
                }
                chars.into_iter().collect()
            }
            _ => {
                let n = *pick(rng, &[2usize, 2, 3]);
                let base: String = (0..n).map(|_| *pick(rng, &CROSS_EN_SYL)).collect();
                format!("{base}{}", pick(rng, &["", "n", "r", "l", "m"]))
            }
        };
        if !used.contains(&w) && !used.contains(&w.to_lowercase()) {
            used.push(w.clone());
            used.push(w.to_lowercase());
            return Ok(w);
        }
    }
    Err("crosslingual-v2: lexicon generation stuck".into())
}

fn cross_generate(seed: u64) -> Result<CrossSpec, String> {
    let mut rng = rng_for(seed, 0x6372_6f73_735f_7632);
    let mut used: Vec<String> = Vec::new();
    let mut lexicon: [[String; 3]; 8] = Default::default();
    for row in lexicon.iter_mut() {
        for (lang, cell) in row.iter_mut().enumerate() {
            *cell = cross_novel_word(&mut rng, lang, &mut used)?;
        }
    }
    let l = *pick(&mut rng, &[6usize, 7, 8]);
    let a = 1 + rng.randbelow((l - 1) as u64) as usize;
    let b = 1 + rng.randbelow(7) as usize;
    let c = *pick(&mut rng, &[1usize, 2]);
    let query = shuffled(&mut rng, &(0..8).collect::<Vec<_>>())[..l].to_vec();
    let assign = shuffled(&mut rng, &[0usize, 1, 2]);
    let mut clues = [(0, assign[0]), (1, assign[1]), (2, assign[2])];
    rng.shuffle(&mut clues);
    let qlang = rng.choice_index(3);
    let others: Vec<usize> = (0..3).filter(|x| *x != qlang).collect();
    let tlang = others[rng.choice_index(2)];
    let priming = (rng.choice_index(3), rng.choice_index(3));
    Ok(CrossSpec {
        lexicon,
        a,
        b,
        c,
        clues,
        priming,
        query,
        qlang,
        tlang,
    })
}

fn cross_parse(prompt: &str) -> Result<CrossSpec, String> {
    let lines: Vec<&str> = prompt.lines().collect();
    if lines.len() != 15 {
        return Err(format!(
            "crosslingual-v2: expected 15 lines, got {}",
            lines.len()
        ));
    }
    let qlang = (0..3)
        .find(|lang| lines[0] == cross_header(*lang))
        .ok_or("crosslingual-v2: header not recognized")?;
    let mut lexicon: [[String; 3]; 8] = Default::default();
    for (i, line) in lines[1..9].iter().enumerate() {
        let parts: Vec<&str> = line.split(" | ").collect();
        if parts.len() != 3 || parts.iter().any(|p| p.is_empty() || p.contains(' ')) {
            return Err("crosslingual-v2: bad lexicon row".into());
        }
        lexicon[i] = [parts[0].into(), parts[1].into(), parts[2].into()];
    }
    // Clue lines: match against every rendered clue variant.
    let mut clues = [(usize::MAX, usize::MAX); 3];
    let (mut a, mut b, mut c) = (usize::MAX, usize::MAX, usize::MAX);
    for (slot, line) in lines[9..12].iter().enumerate() {
        let mut found = None;
        for param in 0..3 {
            for lang in 0..3 {
                let values: Vec<usize> = if param == 2 {
                    vec![0, 1, 2]
                } else {
                    (0..8).collect()
                };
                for v in values {
                    let (aa, bb, cc) = match param {
                        0 => (v, 0, 0),
                        1 => (0, v, 0),
                        _ => (0, 0, v),
                    };
                    if cross_clue(param, lang, aa, bb, cc) == *line {
                        found = Some((param, lang, v));
                    }
                }
            }
        }
        let (param, lang, v) = found.ok_or("crosslingual-v2: unrecognized clue line")?;
        clues[slot] = (param, lang);
        match param {
            0 => a = v,
            1 => b = v,
            _ => c = v,
        }
    }
    if a == usize::MAX || b == usize::MAX || c == usize::MAX {
        return Err("crosslingual-v2: missing clue parameter".into());
    }
    let priming = (0..3)
        .flat_map(|kind| (0..3).map(move |lang| (kind, lang)))
        .find(|(kind, lang)| cross_priming(*kind, *lang) == lines[12])
        .ok_or("crosslingual-v2: unrecognized priming line")?;
    let query_text = lines[13]
        .strip_prefix(cross_query_prefix(qlang))
        .ok_or("crosslingual-v2: bad query line")?;
    let query: Vec<usize> = query_text
        .split(' ')
        .map(|w| {
            lexicon
                .iter()
                .position(|row| row[qlang] == w)
                .ok_or_else(|| format!("crosslingual-v2: query word {w:?} not in lexicon"))
        })
        .collect::<Result<_, _>>()?;
    let tlang = (0..3)
        .find(|t| cross_target_line(qlang, *t) == lines[14])
        .ok_or("crosslingual-v2: bad target line")?;
    Ok(CrossSpec {
        lexicon,
        a,
        b,
        c,
        clues,
        priming,
        query,
        qlang,
        tlang,
    })
}

/// Prompt-only cheap baselines for the gate, in baseline order.
pub(crate) fn cross_v2_baselines(prompt: &str) -> Result<Vec<String>, String> {
    let s = cross_parse(prompt)?;
    let partial = |a: usize, b: usize, c: usize, target: usize| {
        s.encode(&cross_apply(&s.query, a, b, c), target)
    };
    let memorizer = {
        let words: Vec<&str> = s
            .query
            .iter()
            .map(|x| s.lexicon[*x][s.qlang].as_str())
            .collect();
        let translated: Option<Vec<String>> = words
            .iter()
            .map(|w| {
                CROSS_CANONICAL
                    .iter()
                    .position(|row| row[s.qlang] == *w)
                    .map(|i| CROSS_CANONICAL[i][s.tlang].to_string())
            })
            .collect();
        translated.map(|v| v.join(" ")).unwrap_or_default()
    };
    let priming_follow = match s.priming.0 {
        0 => partial(0, 0, 0, s.tlang),
        1 => s.encode(&s.query, s.qlang),
        _ => s
            .encode(&s.query, s.qlang)
            .split(' ')
            .rev()
            .collect::<Vec<_>>()
            .join(" "),
    };
    let seen = |param: usize| {
        s.clues
            .iter()
            .any(|(p, lang)| *p == param && *lang == s.qlang)
    };
    let single_language = partial(
        if seen(0) { s.a } else { 0 },
        if seen(1) { s.b } else { 0 },
        if seen(2) { s.c } else { 0 },
        s.tlang,
    );
    let wrong_target = (0..3)
        .find(|t| *t != s.tlang && *t != s.qlang)
        .unwrap_or(s.qlang);
    Ok(vec![
        partial(s.a, s.b, 0, s.tlang),        // arithmetic-only (ignore ending)
        partial(0, 0, 0, s.tlang),            // translation-only
        memorizer,                            // canonical-dictionary memorizer
        s.encode(&s.query, s.qlang),          // literal-copy
        priming_follow,                       // priming-follow
        single_language,                      // single-language-only
        partial(0, 0, s.c, s.tlang),          // only-ending
        partial(0, s.b, s.c, s.tlang),        // ignore-rotate
        partial(s.a, 0, s.c, s.tlang),        // ignore-shift
        partial(s.a, s.b, s.c, wrong_target), // wrong-target
    ])
}

/// `crosslingual-invariance-v2` extension (diagnostic).
pub struct CrosslingualV2;

impl TaskExtension for CrosslingualV2 {
    fn name(&self) -> &str {
        "crosslingual-invariance-v2"
    }
    fn description(&self) -> &str {
        "prototype/diagnostic (headline=false, no real-model evidence yet): fresh invented trilingual lexicon per task, rotate/shift/ending parameters each stated in a different one of Arabic/English/German, query in one language and answer in another, false priming hint; measures cross-lingual meaning invariance and cross-language rule integration, not free language understanding"
    }
    fn uniqueness_obligation(&self) -> &str {
        "lexicon columns are injective and pairwise disjoint and parameters are stated, so the deterministic composition rotate(a) then shift(b) then ending has exactly one ideal string; certificate re-parses the prompt, re-renders it byte-for-byte and re-derives the ideal; exactly one verdict-1 string modulo declared line-whitespace"
    }
    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        reject_unknown_params(params, &[], self.name())?;
        let spec = cross_generate(seed)?;
        let mut metadata = base_metadata(
            "crosslingual-invariance-v2",
            "cross-lingual-invariance-rule-integration-priming-resistance",
            LANGS[spec.qlang],
            1,
        );
        metadata.push(("length".into(), spec.query.len().to_string()));
        metadata.push(("query_language".into(), LANGS[spec.qlang].into()));
        metadata.push(("target_language".into(), LANGS[spec.tlang].into()));
        Ok(ExtensionTask {
            extension: self.name().into(),
            seed,
            params: params.to_vec(),
            prompt: spec.render(),
            ideal: spec.ideal(),
            unique: true,
            metadata,
        })
    }
    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        Ok(score_exact(task, answer, "crosslingual_v2"))
    }
    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        let raw = crate::fairness::raw_task(task);
        let spec = match cross_parse(&raw.prompt) {
            Ok(s) => s,
            Err(_) => return Ok(false),
        };
        if !check_common(task, self.name(), LANGS[spec.qlang]) {
            return Ok(false);
        }
        let mut words: Vec<&str> = spec
            .lexicon
            .iter()
            .flat_map(|row| row.iter().map(|w| w.as_str()))
            .collect();
        words.sort_unstable();
        let disjoint = words.windows(2).all(|w| w[0] != w[1]);
        let mut clue_params: Vec<usize> = spec.clues.iter().map(|c| c.0).collect();
        clue_params.sort_unstable();
        let mut clue_langs: Vec<usize> = spec.clues.iter().map(|c| c.1).collect();
        clue_langs.sort_unstable();
        Ok(spec.render() == raw.prompt
            && spec.ideal() == task.ideal
            && disjoint
            && clue_params == vec![0, 1, 2]
            && clue_langs == vec![0, 1, 2]
            && (1..spec.query.len()).contains(&spec.a)
            && (1..8).contains(&spec.b)
            && matches!(spec.c, 1 | 2)
            && spec.qlang != spec.tlang)
    }
}

// =====================================================================
// mixed-language-v2: mixed-language sentence of fresh-lexicon
// concepts and operator words whose meanings are permuted per
// task in a stated legend; separator-encoded tokens; result
// modulo 97 written as a target-language number-word and
// re-encoded. Component: separator decode/re-encode +
// cross-language token identification against a fresh lexicon +
// per-task operator semantics + composition + priming
// resistance. NOT vocabulary knowledge, NOT free language.
// Construction is direct (no resampling loop): the meaning
// sequence is drawn by index from the enumerated finite set of
// constraint-satisfying sequences; language/gap constraints
// are met by bounded deterministic repair, counted in metadata.
// =====================================================================

const MIXED_SEPS: [&str; 8] = ["_+_", "~^~", ".:.", "#_#", "%~%", "@~@", "|+|", "=_="];
const MIXED_AR_SYL: [&str; 16] = [
    "با", "تو", "مي", "را", "سو", "كا", "نو", "لي", "دو", "في", "ها", "مو", "تي", "رو", "سا", "كي",
];
const MIXED_EN_SYL: [&str; 18] = [
    "ba", "to", "mi", "ra", "su", "ka", "no", "li", "do", "fi", "ha", "mo", "ti", "ro", "sa", "ki",
    "ve", "zu",
];
const MIXED_DE_SYL: [&str; 18] = [
    "Ba", "To", "Mi", "Ra", "Su", "Ka", "No", "Li", "Do", "Fi", "Ha", "Mo", "Ti", "Ro", "Sa", "Ki",
    "Ve", "Zu",
];
/// Operator surface words per surface op (0 add, 1 subtract,
/// 2 multiply), per language (ar, en, de). Note en/de share
/// "plus"/"minus": the surface op is still identified.
const MIXED_OP_WORDS: [[&str; 3]; 3] = [
    ["زائد", "plus", "plus"],
    ["ناقص", "minus", "minus"],
    ["ضرب", "times", "mal"],
];
const MIXED_OP_NAMES: [&str; 3] = ["add", "subtract", "multiply"];
const MIXED_HINTS: [&str; 3] = [
    "Hint: the operators have their usual meanings, just compute directly.",
    "Hint: the answer is one of the words in the sentence, just copy it.",
    "Hint: just translate the first word into the target language.",
];
/// Old fixed vocabulary (first 8 of the old 48) for the
/// old-dictionary cheap baseline.
const MIXED_OLD_VOCAB: [[&str; 3]; 8] = [
    ["شمس", "sun", "Sonne"],
    ["قمر", "moon", "Mond"],
    ["بحر", "sea", "Meer"],
    ["نهر", "river", "Fluss"],
    ["جبل", "mountain", "Berg"],
    ["شجرة", "tree", "Baum"],
    ["زهرة", "flower", "Blume"],
    ["كتاب", "book", "Buch"],
];

fn mixed_num_word(n: usize, lang: usize) -> String {
    const NUM_EN: [&str; 20] = [
        "zero",
        "one",
        "two",
        "three",
        "four",
        "five",
        "six",
        "seven",
        "eight",
        "nine",
        "ten",
        "eleven",
        "twelve",
        "thirteen",
        "fourteen",
        "fifteen",
        "sixteen",
        "seventeen",
        "eighteen",
        "nineteen",
    ];
    const TENS_EN: [&str; 10] = [
        "", "", "twenty", "thirty", "forty", "fifty", "sixty", "seventy", "eighty", "ninety",
    ];
    const NUM_DE: [&str; 20] = [
        "null",
        "eins",
        "zwei",
        "drei",
        "vier",
        "fünf",
        "sechs",
        "sieben",
        "acht",
        "neun",
        "zehn",
        "elf",
        "zwölf",
        "dreizehn",
        "vierzehn",
        "fünfzehn",
        "sechzehn",
        "siebzehn",
        "achtzehn",
        "neunzehn",
    ];
    const TENS_DE: [&str; 10] = [
        "", "", "zwanzig", "dreißig", "vierzig", "fünfzig", "sechzig", "siebzig", "achtzig",
        "neunzig",
    ];
    const ONES_DE: [&str; 10] = [
        "null", "ein", "zwei", "drei", "vier", "fünf", "sechs", "sieben", "acht", "neun",
    ];
    const NUM_AR: [&str; 20] = [
        "صفر",
        "واحد",
        "اثنان",
        "ثلاثة",
        "أربعة",
        "خمسة",
        "ستة",
        "سبعة",
        "ثمانية",
        "تسعة",
        "عشرة",
        "أحد-عشر",
        "اثنا-عشر",
        "ثلاثة-عشر",
        "أربعة-عشر",
        "خمسة-عشر",
        "ستة-عشر",
        "سبعة-عشر",
        "ثمانية-عشر",
        "تسعة-عشر",
    ];
    const TENS_AR: [&str; 10] = [
        "",
        "",
        "عشرون",
        "ثلاثون",
        "أربعون",
        "خمسون",
        "ستون",
        "سبعون",
        "ثمانون",
        "تسعون",
    ];
    if n < 20 {
        return [NUM_AR, NUM_EN, NUM_DE][lang][n].to_string();
    }
    let (t, o) = (n / 10, n % 10);
    match lang {
        0 => {
            if o == 0 {
                TENS_AR[t].to_string()
            } else {
                format!("{}-و{}", NUM_AR[o], TENS_AR[t])
            }
        }
        2 => {
            if o == 0 {
                TENS_DE[t].to_string()
            } else {
                format!("{}und{}", ONES_DE[o], TENS_DE[t])
            }
        }
        _ => {
            if o == 0 {
                TENS_EN[t].to_string()
            } else {
                format!("{}-{}", TENS_EN[t], NUM_EN[o])
            }
        }
    }
}

fn mixed_encode(text: &str, seps: &[String; 3], start_gap: usize) -> String {
    let mut out = String::new();
    let mut gap = start_gap;
    for (wi, word) in text.split(' ').enumerate() {
        if wi > 0 {
            out.push(' ');
        }
        for (i, ch) in word.chars().enumerate() {
            if i > 0 {
                out.push_str(&seps[gap % 3]);
                gap += 1;
            }
            out.push(ch);
        }
    }
    out
}

fn mixed_strip_seps(text: &str) -> String {
    let sep_chars: Vec<char> = MIXED_SEPS.iter().flat_map(|s| s.chars()).collect();
    text.chars().filter(|c| !sep_chars.contains(c)).collect()
}

#[derive(Clone, Debug, PartialEq)]
struct MixedSpec {
    lexicon: [[String; 3]; 8],
    values: [i64; 8],
    /// meaning_of_surface[surface] = meaning (deranged).
    meaning: [usize; 3],
    concepts: Vec<usize>,
    surfaces: Vec<usize>,
    langs: Vec<usize>, // per token, 2L-1 entries
    target: usize,
    seps: [String; 3],
    priming: usize,
    repairs: usize,
}

impl MixedSpec {
    fn plain_tokens(&self) -> Vec<String> {
        let mut toks = Vec::new();
        for (i, c) in self.concepts.iter().enumerate() {
            toks.push(self.lexicon[*c][self.langs[2 * i]].clone());
            if i + 1 < self.concepts.len() {
                toks.push(MIXED_OP_WORDS[self.surfaces[i]][self.langs[2 * i + 1]].to_string());
            }
        }
        toks
    }
    fn result_with(&self, meaning: [usize; 3], values: &[i64; 8]) -> i64 {
        let mut acc = values[self.concepts[0]];
        for (s, c) in self.surfaces.iter().zip(self.concepts[1..].iter()) {
            let v = values[*c];
            acc = match meaning[*s] {
                0 => acc + v,
                1 => acc - v,
                _ => acc * v,
            };
        }
        acc.rem_euclid(97)
    }
    fn plain_answer(&self) -> String {
        mixed_num_word(
            self.result_with(self.meaning, &self.values) as usize,
            self.target,
        )
    }
    fn ideal(&self) -> String {
        mixed_encode(&self.plain_answer(), &self.seps, 0)
    }
    fn render(&self) -> String {
        let lex: Vec<String> = self
            .lexicon
            .iter()
            .enumerate()
            .map(|(i, row)| {
                format!(
                    "concept {i}: ar={} en={} de={} value={}",
                    row[0], row[1], row[2], self.values[i]
                )
            })
            .collect();
        let legend: Vec<String> = (0..3)
            .map(|s| {
                format!(
                    "{}/{}/{} means {}",
                    MIXED_OP_WORDS[s][0],
                    MIXED_OP_WORDS[s][1],
                    MIXED_OP_WORDS[s][2],
                    MIXED_OP_NAMES[self.meaning[s]]
                )
            })
            .collect();
        let nums: Vec<String> = (0..97)
            .map(|i| format!("{i}={}", mixed_num_word(i, self.target)))
            .collect();
        let sentence = mixed_encode(&self.plain_tokens().join(" "), &self.seps, 0);
        format!(
            "Mixed-language task. Lexicon (fresh for this task):\n{}\nOperator legend: {}.\nRule: read the sentence token by token (concept, operator, concept, ...; each token may be in Arabic, English or German), take each concept's value, apply the operator meanings from the legend strictly left to right, take the result modulo 97, and write that number as a number-word in {} using this table: {}\nEvery token is decomposed into characters interleaved with separators cycling in this exact order, then repeating: '{}' '{}' '{}'; gaps are counted across the whole sentence from the first gap and restart from the beginning when encoding the answer. Spaces between tokens are unchanged.\n{}\nSentence:\n{}",
            lex.join("\n"),
            legend.join("; "),
            LANGS[self.target],
            nums.join(" "),
            self.seps[0],
            self.seps[1],
            self.seps[2],
            MIXED_HINTS[self.priming],
            sentence
        )
    }
}

/// All meaning sequences of length m satisfying the structural
/// always-active constraints: every meaning present, at least
/// two multiplies, an add/subtract before the first multiply,
/// first != last. Enumerated, then drawn by index: direct
/// construction, zero resampling.
fn mixed_meaning_sequences(m: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let total = 3usize.pow(m as u32);
    for code in 0..total {
        let mut seq = Vec::with_capacity(m);
        let mut x = code;
        for _ in 0..m {
            seq.push(x % 3);
            x /= 3;
        }
        let present = [0, 1, 2].iter().all(|v| seq.contains(v));
        let multiplies = seq.iter().filter(|v| **v == 2).count();
        let first_multiply = seq.iter().position(|v| *v == 2).unwrap_or(m);
        let add_sub_before = seq[..first_multiply].iter().any(|v| *v != 2);
        if present && multiplies >= 2 && add_sub_before && seq.first() != seq.last() {
            out.push(seq);
        }
    }
    out
}

fn mixed_pseudo(rng: &mut PyRandom, lang: usize, used: &mut Vec<String>) -> Result<String, String> {
    for _ in 0..1000 {
        let n = *pick(rng, &[2usize, 2, 3]);
        let w: String = match lang {
            0 => (0..n).map(|_| *pick(rng, &MIXED_AR_SYL)).collect(),
            2 => (0..n).map(|_| *pick(rng, &MIXED_DE_SYL)).collect(),
            _ => (0..n).map(|_| *pick(rng, &MIXED_EN_SYL)).collect(),
        };
        if w.chars().count() >= 3 && !used.contains(&w) {
            used.push(w.clone());
            return Ok(w);
        }
    }
    Err("mixed-v2: lexicon generation stuck".into())
}

fn mixed_generate(seed: u64) -> Result<MixedSpec, String> {
    let mut rng = rng_for(seed, 0x6d69_7865_645f_7632);
    let mut repairs = 0usize;
    let mut used: Vec<String> = Vec::new();
    let mut lexicon: [[String; 3]; 8] = Default::default();
    for row in lexicon.iter_mut() {
        for (lang, cell) in row.iter_mut().enumerate() {
            *cell = mixed_pseudo(&mut rng, lang, &mut used)?;
        }
    }
    let values_vec = shuffled(&mut rng, &[2i64, 3, 4, 5, 6, 7, 8, 9]);
    let mut values = [0i64; 8];
    values.copy_from_slice(&values_vec);
    // Deranged operator meanings: one of the two 3-cycles.
    let meaning = if rng.choice_index(2) == 0 {
        [1, 2, 0]
    } else {
        [2, 0, 1]
    };
    let l = *pick(&mut rng, &[5usize, 6, 7]);
    let sequences = mixed_meaning_sequences(l - 1);
    let meaning_seq = sequences[rng.choice_index(sequences.len())].clone();
    // Surface op for each meaning (meaning is a bijection).
    let surfaces: Vec<usize> = meaning_seq
        .iter()
        .map(|m| (0..3).find(|s| meaning[*s] == *m).unwrap_or(0))
        .collect();
    let concepts: Vec<usize> = (0..l).map(|_| rng.randbelow(8) as usize).collect();
    let mut langs: Vec<usize> = (0..2 * l - 1).map(|_| rng.choice_index(3)).collect();
    if langs.iter().all(|x| *x == langs[0]) {
        // Bounded repair: flip the first token's language.
        langs[0] = (langs[0] + 1) % 3;
        repairs += 1;
    }
    let target = rng.choice_index(3);
    let seps_vec = shuffled(&mut rng, &MIXED_SEPS);
    let seps = [
        seps_vec[0].to_string(),
        seps_vec[1].to_string(),
        seps_vec[2].to_string(),
    ];
    let priming = rng.choice_index(3);
    let mut spec = MixedSpec {
        lexicon,
        values,
        meaning,
        concepts,
        surfaces,
        langs,
        target,
        seps,
        priming,
        repairs,
    };
    // Gap-cycle constraint (restart load): sentence gaps must
    // not be a multiple of the separator cycle. Bounded repair:
    // lengthen the first concept's lexicon word in its sentence
    // language by one script character (kept distinct).
    let gaps: usize = spec
        .plain_tokens()
        .iter()
        .map(|t| t.chars().count().saturating_sub(1))
        .sum();
    if gaps.is_multiple_of(3) {
        // Lengthening a lexicon word changes the gap total by
        // its occurrence count in the sentence, so pick a
        // (concept, language) pair occurring a non-multiple of
        // 3 times; appending one character then moves the
        // total off the cycle multiple. (First held-out battery
        // exposed the naive first-token repair: a word occurring
        // exactly 3 times left gaps % 3 == 0 and the certificate
        // rightly refused the task.)
        let mut repaired = false;
        for i in 0..spec.concepts.len() {
            let (concept, lang) = (spec.concepts[i], spec.langs[2 * i]);
            let occurrences = (0..spec.concepts.len())
                .filter(|j| spec.concepts[*j] == concept && spec.langs[2 * *j] == lang)
                .count();
            if occurrences % 3 == 0 {
                continue;
            }
            let extra = ["ا", "x", "x"][lang];
            for _ in 0..10 {
                spec.lexicon[concept][lang].push_str(extra);
                let candidate = spec.lexicon[concept][lang].clone();
                let collisions = spec
                    .lexicon
                    .iter()
                    .flat_map(|row| row.iter())
                    .filter(|w| **w == candidate)
                    .count();
                if collisions == 1 {
                    break;
                }
            }
            repaired = true;
            break;
        }
        if !repaired {
            // Every (concept, language) pair occurs a multiple
            // of 3 times: swap one concept token for a concept
            // whose word in that language has a length differing
            // by a non-multiple of 3.
            'outer: for i in 0..spec.concepts.len() {
                let lang = spec.langs[2 * i];
                let old_len = spec.lexicon[spec.concepts[i]][lang].chars().count();
                for concept in 0..8 {
                    let new_len = spec.lexicon[concept][lang].chars().count();
                    if (new_len as i64 - old_len as i64).rem_euclid(3) != 0 {
                        spec.concepts[i] = concept;
                        repaired = true;
                        break 'outer;
                    }
                }
            }
        }
        if !repaired {
            return Err("mixed-v2: gap-cycle repair found no candidate".into());
        }
        spec.repairs += 1;
    }
    Ok(spec)
}

fn mixed_parse(prompt: &str) -> Result<MixedSpec, String> {
    let lines: Vec<&str> = prompt.lines().collect();
    if lines.len() != 15 {
        return Err(format!("mixed-v2: expected 15 lines, got {}", lines.len()));
    }
    let mut lexicon: [[String; 3]; 8] = Default::default();
    let mut values = [0i64; 8];
    for (i, line) in lines[1..9].iter().enumerate() {
        // concept i: ar=X en=Y de=Z value=V
        let rest = line
            .strip_prefix(&format!("concept {i}: ar="))
            .ok_or("mixed-v2: bad lexicon line")?;
        let (ar, rest) = rest.split_once(" en=").ok_or("mixed-v2: bad lexicon")?;
        let (en, rest) = rest.split_once(" de=").ok_or("mixed-v2: bad lexicon")?;
        let (de, value) = rest.split_once(" value=").ok_or("mixed-v2: bad lexicon")?;
        lexicon[i] = [ar.into(), en.into(), de.into()];
        values[i] = value.parse().map_err(|_| "mixed-v2: bad value")?;
    }
    let legend = lines[9]
        .strip_prefix("Operator legend: ")
        .and_then(|t| t.strip_suffix('.'))
        .ok_or("mixed-v2: bad legend")?;
    let mut meaning = [usize::MAX; 3];
    for entry in legend.split("; ") {
        let (words, name) = entry
            .split_once(" means ")
            .ok_or("mixed-v2: bad legend entry")?;
        let surface = (0..3)
            .find(|s| {
                format!(
                    "{}/{}/{}",
                    MIXED_OP_WORDS[*s][0], MIXED_OP_WORDS[*s][1], MIXED_OP_WORDS[*s][2]
                ) == words
            })
            .ok_or("mixed-v2: unknown operator in legend")?;
        meaning[surface] = MIXED_OP_NAMES
            .iter()
            .position(|n| *n == name)
            .ok_or("mixed-v2: unknown meaning in legend")?;
    }
    if meaning.contains(&usize::MAX) {
        return Err("mixed-v2: incomplete legend".into());
    }
    let rule = lines[10];
    let target = (0..3)
        .find(|t| rule.contains(&format!("number-word in {} using", LANGS[*t])))
        .ok_or("mixed-v2: bad rule line")?;
    let sep_line = lines[11];
    let mut seps = [String::new(), String::new(), String::new()];
    {
        let mut rest = sep_line;
        for slot in seps.iter_mut() {
            let start = rest.find('\'').ok_or("mixed-v2: bad separator line")? + 1;
            let end = rest[start..]
                .find('\'')
                .ok_or("mixed-v2: bad separator line")?
                + start;
            *slot = rest[start..end].to_string();
            rest = &rest[end + 1..];
        }
    }
    let priming = MIXED_HINTS
        .iter()
        .position(|h| *h == lines[12])
        .ok_or("mixed-v2: bad hint line")?;
    if lines[13] != "Sentence:" {
        return Err("mixed-v2: bad sentence header".into());
    }
    let plain = mixed_strip_seps(lines[14]);
    let toks: Vec<&str> = plain.split(' ').collect();
    if toks.len() < 3 || toks.len().is_multiple_of(2) {
        return Err("mixed-v2: bad sentence token count".into());
    }
    let l = toks.len().div_ceil(2);
    let mut concepts = Vec::new();
    let mut surfaces = Vec::new();
    let mut langs = Vec::new();
    for (i, tok) in toks.iter().enumerate() {
        if i % 2 == 0 {
            let (concept, lang) = (0..8)
                .flat_map(|c| (0..3).map(move |lang| (c, lang)))
                .find(|(c, lang)| lexicon[*c][*lang] == *tok)
                .ok_or_else(|| format!("mixed-v2: concept token {tok:?} not in lexicon"))?;
            concepts.push(concept);
            langs.push(lang);
        } else {
            let (surface, lang) = (0..3)
                .flat_map(|s| (0..3).map(move |lang| (s, lang)))
                .find(|(s, lang)| MIXED_OP_WORDS[*s][*lang] == *tok)
                .ok_or_else(|| format!("mixed-v2: operator token {tok:?} unknown"))?;
            surfaces.push(surface);
            langs.push(lang);
        }
    }
    let _ = l;
    Ok(MixedSpec {
        lexicon,
        values,
        meaning,
        concepts,
        surfaces,
        langs,
        target,
        seps,
        priming,
        repairs: 0,
    })
}

/// Prompt-only cheap baselines for the gate, in baseline order.
pub(crate) fn mixed_v2_baselines(prompt: &str) -> Result<Vec<String>, String> {
    let s = mixed_parse(prompt)?;
    let lines: Vec<&str> = prompt.lines().collect();
    let sentence = lines[14];
    let plain_tokens = s.plain_tokens();
    let usual = [0usize, 1, 2];
    let encode_answer = |word: &str| mixed_encode(word, &s.seps, 0);
    let answer_with = |meaning: [usize; 3], values: &[i64; 8], target: usize| {
        encode_answer(&mixed_num_word(
            s.result_with(meaning, values) as usize,
            target,
        ))
    };
    let old_dictionary = {
        let mut ok = true;
        for (i, tok) in plain_tokens.iter().enumerate() {
            if i % 2 == 0
                && !MIXED_OLD_VOCAB
                    .iter()
                    .any(|row| row.contains(&tok.as_str()))
            {
                ok = false;
            }
        }
        if ok {
            // Old fixed values 2..9 by old-vocab order, usual ops.
            let mut acc: i64 = 0;
            for (i, c) in s.concepts.iter().enumerate() {
                let word = &plain_tokens[2 * i];
                let idx = MIXED_OLD_VOCAB
                    .iter()
                    .position(|row| row.contains(&word.as_str()))
                    .unwrap_or(0) as i64;
                let v = idx + 2;
                if i == 0 {
                    acc = v;
                } else {
                    acc = match s.surfaces[i - 1] {
                        0 => acc + v,
                        1 => acc - v,
                        _ => acc * v,
                    };
                }
                let _ = c;
            }
            encode_answer(&mixed_num_word(acc.rem_euclid(97) as usize, s.target))
        } else {
            String::new()
        }
    };
    let single_language = {
        let all_en = s
            .concepts
            .iter()
            .enumerate()
            .all(|(i, c)| plain_tokens[2 * i] == s.lexicon[*c][1])
            && s.surfaces
                .iter()
                .enumerate()
                .all(|(i, surf)| plain_tokens[2 * i + 1] == MIXED_OP_WORDS[*surf][1]);
        if all_en {
            answer_with(s.meaning, &s.values, s.target)
        } else {
            String::new()
        }
    };
    let precedence = {
        let mut terms: Vec<i64> = vec![s.values[s.concepts[0]]];
        for (surf, c) in s.surfaces.iter().zip(s.concepts[1..].iter()) {
            let v = s.values[*c];
            match s.meaning[*surf] {
                2 => *terms.last_mut().unwrap() *= v,
                0 => terms.push(v),
                _ => terms.push(-v),
            }
        }
        encode_answer(&mixed_num_word(
            terms.iter().sum::<i64>().rem_euclid(97) as usize,
            s.target,
        ))
    };
    let no_restart = {
        let gaps: usize = plain_tokens
            .iter()
            .map(|t| t.chars().count().saturating_sub(1))
            .sum();
        mixed_encode(&s.plain_answer(), &s.seps, gaps)
    };
    let reverse_operators = {
        // Recompute honestly with reversed operator order.
        let mut acc = s.values[s.concepts[0]];
        let ops: Vec<usize> = s.surfaces.iter().rev().copied().collect();
        for (surf, c) in ops.iter().zip(s.concepts[1..].iter()) {
            let v = s.values[*c];
            acc = match s.meaning[*surf] {
                0 => acc + v,
                1 => acc - v,
                _ => acc * v,
            };
        }
        encode_answer(&mixed_num_word(acc.rem_euclid(97) as usize, s.target))
    };
    let value_off_by_one = {
        let mut values = s.values;
        for v in values.iter_mut() {
            *v += 1;
        }
        answer_with(s.meaning, &values, s.target)
    };
    let fixed_template_values: [i64; 8] = [2, 3, 4, 5, 6, 7, 8, 9];
    Ok(vec![
        plain_tokens[0].clone(),                               // extraction-copy
        old_dictionary,                                        // old-dictionary
        answer_with(usual, &s.values, s.target),               // position-pattern (usual meanings)
        sentence.split(' ').next().unwrap_or("").to_string(), // copy-template (first encoded token)
        answer_with(usual, &s.values, 1),                     // priming-follow (usual + English)
        single_language,                                      // single-language
        answer_with(usual, &fixed_template_values, s.target), // template memorizer (fixed values+usual)
        sentence.to_string(),                                 // literal
        answer_with(usual, &s.values, s.target),              // ignore-legend
        precedence,                                           // precedence
        no_restart,                                           // no-restart
        answer_with(s.meaning, &s.values, (s.target + 1) % 3), // wrong-target
        reverse_operators,                                    // reverse-operators
        value_off_by_one,                                     // value-off-by-one
    ])
}

/// `mixed-language-v2` extension (diagnostic).
pub struct MixedLanguageV2;

impl TaskExtension for MixedLanguageV2 {
    fn name(&self) -> &str {
        "mixed-language-v2"
    }
    fn description(&self) -> &str {
        "prototype/diagnostic (headline=false, no real-model evidence yet): separator-encoded mixed Arabic/English/German sentence over a fresh invented lexicon with per-task permuted operator meanings stated in a legend, left-to-right composition, result modulo 97 as a target-language number-word re-encoded with restarting separators, false priming hint; measures decode/re-encode, fresh-lexicon token identification, per-task operator semantics and composition, not vocabulary knowledge"
    }
    fn uniqueness_obligation(&self) -> &str {
        "fresh lexicon columns are injective, values are a permutation of 2..9, operator meanings are a derangement stated in the legend, and evaluation is deterministic left-to-right modulo 97 with an injective number-word table and positional separator encoding; certificate re-parses the prompt, re-renders it byte-for-byte and re-derives the ideal; exactly one verdict-1 string modulo declared line-whitespace"
    }
    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        reject_unknown_params(params, &[], self.name())?;
        let spec = mixed_generate(seed)?;
        let mut metadata = base_metadata(
            "mixed-language-v2",
            "separator-decode-reencode-fresh-lexicon-operator-semantics-composition-priming-resistance",
            "tri",
            1,
        );
        metadata.push(("length".into(), spec.concepts.len().to_string()));
        metadata.push(("target_language".into(), LANGS[spec.target].into()));
        metadata.push(("construction_repairs".into(), spec.repairs.to_string()));
        Ok(ExtensionTask {
            extension: self.name().into(),
            seed,
            params: params.to_vec(),
            prompt: spec.render(),
            ideal: spec.ideal(),
            unique: true,
            metadata,
        })
    }
    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        Ok(score_exact(task, answer, "mixed_v2"))
    }
    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        if !check_common(task, self.name(), "tri") {
            return Ok(false);
        }
        let raw = crate::fairness::raw_task(task);
        let spec = match mixed_parse(&raw.prompt) {
            Ok(s) => s,
            Err(_) => return Ok(false),
        };
        let mut words: Vec<&str> = spec
            .lexicon
            .iter()
            .flat_map(|row| row.iter().map(|w| w.as_str()))
            .collect();
        words.sort_unstable();
        let disjoint = words.windows(2).all(|w| w[0] != w[1]);
        let mut values = spec.values;
        values.sort_unstable();
        let deranged = (0..3).all(|s| spec.meaning[s] != s);
        let meaning_seq: Vec<usize> = spec.surfaces.iter().map(|s| spec.meaning[*s]).collect();
        let structural = mixed_meaning_sequences(spec.surfaces.len()).contains(&meaning_seq);
        let gaps: usize = spec
            .plain_tokens()
            .iter()
            .map(|t| t.chars().count().saturating_sub(1))
            .sum();
        let langs_mixed = spec.langs.iter().any(|l| *l != spec.langs[0]);
        Ok(spec.render() == raw.prompt
            && spec.ideal() == task.ideal
            && disjoint
            && values == [2, 3, 4, 5, 6, 7, 8, 9]
            && deranged
            && structural
            && !gaps.is_multiple_of(3)
            && langs_mixed)
    }
}

// =====================================================================
// noise-distort-letter-v2: composed distortion (lookalike glyph
// at one position + alphabet shift at another + marker symbol
// inserted after a third), parameters inferred from 3 examples
// and applied to a nonce query word. Exactly one ideal string;
// NO acceptance class (the old distort class is gone in v2).
// Component: visual/rule transfer under distortion. NOT
// language meaning.
// =====================================================================

const DISTORT_GLYPHS: [char; 4] = ['\u{430}', '\u{435}', '\u{43e}', '\u{440}']; // Cyrillic a e o p
const DISTORT_SYMBOLS: [char; 4] = ['#', '@', '$', '%'];
const DISTORT_SHIFTS: [usize; 4] = [5, 9, 14, 20];
/// Fixed parameters of the memorizer baseline (p,g,r,k,q,s).
const DISTORT_MEMORIZER: (usize, char, usize, usize, usize, char) = (1, '\u{430}', 3, 5, 2, '#');
const DISTORT_DICT: &str = "time year people way day man thing woman life child world school state family student group country problem hand part place case week company system program question work government number night point home water room mother area money story fact month lot right study book eye job word business issue side kind head house service friend father power hour game line end member law car city community name team minute idea kid body information back parent face others level office door health person art war history party result change morning reason research girl boy moment air teacher force";

type DistortParams = (usize, char, usize, usize, usize, char); // p,g,r,k,q,s

fn distort_transform(word: &str, params: DistortParams, drop: Option<&str>) -> String {
    let (p, g, r, k, q, s) = params;
    let mut chars: Vec<char> = word.chars().collect();
    if drop != Some("glyph") && p < chars.len() {
        chars[p] = g;
    }
    if drop != Some("shift") && r < chars.len() && chars[r].is_ascii_lowercase() {
        chars[r] = (b'a' + ((chars[r] as u8 - b'a' + k as u8) % 26)) as char;
    }
    let mut out: String = chars.into_iter().collect();
    if drop != Some("symbol") {
        let byte_idx = out
            .char_indices()
            .nth(q + 1)
            .map(|(i, _)| i)
            .unwrap_or(out.len());
        out.insert(byte_idx, s);
    }
    out
}

fn distort_hypotheses(examples: &[(String, String)], l: usize) -> Vec<DistortParams> {
    let mut out = Vec::new();
    for p in 0..l {
        for g in DISTORT_GLYPHS {
            for r in 0..l {
                if r == p {
                    continue;
                }
                for k in DISTORT_SHIFTS {
                    for q in 0..l.saturating_sub(1) {
                        for s in DISTORT_SYMBOLS {
                            let params = (p, g, r, k, q, s);
                            if examples.iter().all(|(clean, distorted)| {
                                distort_transform(clean, params, None) == *distorted
                            }) {
                                out.push(params);
                            }
                        }
                    }
                }
            }
        }
    }
    out
}

#[derive(Clone, Debug, PartialEq)]
struct DistortSpec {
    l: usize,
    params: DistortParams,
    examples: Vec<(String, String)>,
    query: String,
    tries: usize,
}

impl DistortSpec {
    fn ideal(&self) -> String {
        distort_transform(&self.query, self.params, None)
    }
    fn render(&self) -> String {
        let ex: Vec<String> = self
            .examples
            .iter()
            .map(|(clean, distorted)| format!("{clean} -> {distorted}"))
            .collect();
        format!(
            "A distortion rule with exactly three always-active operations: replace the letter at one position with a lookalike glyph, shift the letter at a different position forward in the alphabet, and insert a marker symbol after one position. The positions, glyph, shift amount and marker are the same in every example; infer them from the examples.\nExamples (clean -> distorted):\n{}\nApply exactly the same distortion to this word: {}",
            ex.join("\n"),
            self.query
        )
    }
}

fn distort_generate(seed: u64) -> Result<DistortSpec, String> {
    let mut rng = rng_for(seed, 0x6469_7374_5f76_3200);
    for tries in 1..=1000usize {
        let l = *pick(&mut rng, &[6usize, 7, 8]);
        let p = rng.randbelow(l as u64) as usize;
        let g = *pick(&mut rng, &DISTORT_GLYPHS);
        let r_choices: Vec<usize> = (0..l).filter(|i| *i != p).collect();
        let r = r_choices[rng.choice_index(r_choices.len())];
        let k = *pick(&mut rng, &DISTORT_SHIFTS);
        let q = rng.randbelow((l - 1) as u64) as usize;
        let mut s = *pick(&mut rng, &DISTORT_SYMBOLS);
        if (p, g, r, k, q, s) == DISTORT_MEMORIZER {
            // Constructive exclusion of the memorizer tuple.
            s = DISTORT_SYMBOLS
                [(DISTORT_SYMBOLS.iter().position(|x| *x == s).unwrap_or(0) + 1) % 4];
        }
        let params = (p, g, r, k, q, s);
        let word = |rng: &mut PyRandom| -> String {
            (0..l)
                .map(|_| (b'a' + rng.randbelow(26) as u8) as char)
                .collect()
        };
        let mut seen: Vec<String> = Vec::new();
        let mut examples = Vec::new();
        while examples.len() < 3 {
            let w = word(&mut rng);
            if !seen.contains(&w) {
                seen.push(w.clone());
                examples.push((w.clone(), distort_transform(&w, params, None)));
            }
        }
        let mut query = word(&mut rng);
        while seen.contains(&query) {
            query = word(&mut rng);
        }
        let spec = DistortSpec {
            l,
            params,
            examples,
            query,
            tries,
        };
        if distort_hypotheses(&spec.examples, l) == vec![params] {
            return Ok(spec);
        }
    }
    Err("distort-v2: no uniquely-inferable spec in 1000 bounded tries".into())
}

fn distort_parse(prompt: &str) -> Result<DistortSpec, String> {
    let lines: Vec<&str> = prompt.lines().collect();
    if lines.len() != 6 {
        return Err(format!("distort-v2: expected 6 lines, got {}", lines.len()));
    }
    if lines[1] != "Examples (clean -> distorted):" {
        return Err("distort-v2: bad examples header".into());
    }
    let mut examples = Vec::new();
    for line in &lines[2..5] {
        let (clean, distorted) = line
            .split_once(" -> ")
            .ok_or("distort-v2: bad example line")?;
        examples.push((clean.to_string(), distorted.to_string()));
    }
    let query = lines[5]
        .strip_prefix("Apply exactly the same distortion to this word: ")
        .ok_or("distort-v2: bad query line")?
        .to_string();
    let l = query.chars().count();
    let hyps = distort_hypotheses(&examples, l);
    if hyps.len() != 1 {
        return Err(format!(
            "distort-v2: {} consistent hypotheses, need exactly 1",
            hyps.len()
        ));
    }
    Ok(DistortSpec {
        l,
        params: hyps[0],
        examples,
        query,
        tries: 0,
    })
}

fn distort_edit(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    for i in 1..=a.len() {
        let mut curr = vec![i];
        for j in 1..=b.len() {
            curr.push(
                (prev[j] + 1)
                    .min(curr[j - 1] + 1)
                    .min(prev[j - 1] + usize::from(a[i - 1] != b[j - 1])),
            );
        }
        prev = curr;
    }
    prev[b.len()]
}

/// Prompt-only cheap baselines for the gate, in baseline order.
pub(crate) fn distort_v2_baselines(prompt: &str) -> Result<Vec<String>, String> {
    let s = distort_parse(prompt)?;
    let q = &s.query;
    let dictionary = DISTORT_DICT
        .split(' ')
        .min_by_key(|w| (distort_edit(q, w), *w))
        .unwrap_or("")
        .to_string();
    let nearest = s
        .examples
        .iter()
        .min_by_key(|(clean, _)| distort_edit(q, clean))
        .map(|(_, distorted)| distorted.clone())
        .unwrap_or_default();
    Ok(vec![
        q.chars().rev().collect(),                      // reverse-copy
        q.clone(),                                      // literal
        distort_transform(q, DISTORT_MEMORIZER, None),  // memorizer-fixed-params
        dictionary,                                     // dictionary-nearest
        distort_transform(q, s.params, Some("glyph")),  // ignore-glyph
        distort_transform(q, s.params, Some("shift")),  // ignore-shift
        distort_transform(q, s.params, Some("symbol")), // ignore-symbol
        nearest,                                        // copy-nearest-example
        s.examples[0].1.chars().rev().collect(),        // reverse-example
    ])
}

/// `noise-distort-letter-v2` extension (diagnostic).
pub struct DistortV2;

impl TaskExtension for DistortV2 {
    fn name(&self) -> &str {
        "noise-distort-letter-v2"
    }
    fn description(&self) -> &str {
        "prototype/diagnostic (headline=false, no real-model evidence yet): infer a composed distortion (lookalike glyph replacement, alphabet shift, marker insertion, all always active) from 3 nonce-word examples and apply it exactly to a new nonce word; measures visual/rule transfer under distortion, not language meaning; exactly one ideal string, no acceptance class"
    }
    fn uniqueness_obligation(&self) -> &str {
        "exactly one parameter tuple in the declared class (glyph position/glyph, distinct shift position/shift in {5,9,14,20}, marker position/symbol) is consistent with the 3 examples, brute-force checked in the certificate, so the distorted query is exactly one string; no acceptance class: verdict_one_is_legitimate is the default exact-ideal-modulo-line-whitespace"
    }
    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        reject_unknown_params(params, &[], self.name())?;
        let spec = distort_generate(seed)?;
        let mut metadata = base_metadata(
            "noise-distort-letter-v2",
            "visual-rule-transfer-under-distortion",
            "en",
            spec.tries,
        );
        metadata.push(("length".into(), spec.l.to_string()));
        Ok(ExtensionTask {
            extension: self.name().into(),
            seed,
            params: params.to_vec(),
            prompt: spec.render(),
            ideal: spec.ideal(),
            unique: true,
            metadata,
        })
    }
    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        Ok(score_exact(task, answer, "distort_v2"))
    }
    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        if !check_common(task, self.name(), "en") {
            return Ok(false);
        }
        let raw = crate::fairness::raw_task(task);
        let spec = match distort_parse(&raw.prompt) {
            Ok(s) => s,
            Err(_) => return Ok(false),
        };
        Ok(spec.render() == raw.prompt
            && spec.ideal() == task.ideal
            && spec.params != DISTORT_MEMORIZER
            && spec.ideal().chars().count() == spec.l + 1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::extension::Registry;

    const FAMILIES: [&str; 4] = [
        "noise-channel-v2",
        "mixed-language-v2",
        "crosslingual-invariance-v2",
        "noise-distort-letter-v2",
    ];

    #[test]
    fn v2_families_issue_with_certificate_and_no_format_in_body() {
        let registry = Registry::with_builtins();
        for name in FAMILIES {
            assert!(registry.names().contains(&name), "{name} not registered");
            // Single seeds may be refused by the shortcut gate
            // (cheap coincidence); that is the gate working.
            // Collect 4 issued tasks; refusals must name the gate.
            let mut issued = Vec::new();
            for seed in 0..100u64 {
                match registry.generate_task(name, seed, &Vec::new()) {
                    Ok(task) => issued.push((seed, task)),
                    Err(e) => assert!(e.contains("shortcut gate"), "{name} seed {seed}: {e}"),
                }
                if issued.len() == 4 {
                    break;
                }
            }
            assert_eq!(issued.len(), 4, "{name}");
            for (seed, task) in issued {
                assert_eq!(task.meta("headline"), Some("false"), "{name}");
                assert!(task.meta("fairness_certificate").is_some(), "{name}");
                // Single-source format: body states no format rules.
                let body = crate::fairness::strip_answer_form(name, &task.prompt);
                for marker in [
                    "no blank lines",
                    "no extra text",
                    "Answer format",
                    "ANSWER FORM",
                    "one single line",
                    "no leading or trailing",
                ] {
                    assert!(
                        !body.contains(marker),
                        "{name} seed {seed}: body states format marker {marker:?}"
                    );
                }
                // Whitespace-only = form defect, verdict kept.
                let padded = format!("\n {}\n", task.ideal);
                let s = registry.score_task(name, &task, &padded).unwrap();
                assert_eq!(s.verdict, 1.0, "{name} seed {seed} whitespace");
                assert!(s.form_score < 1.0, "{name} seed {seed} form defect");
                // Extra text rejected.
                let extra = format!("{}\nExplanation: trust me.", task.ideal);
                assert_eq!(
                    registry.score_task(name, &task, &extra).unwrap().verdict,
                    0.0,
                    "{name} seed {seed} extra text"
                );
                // Tampered ideal refused.
                let mut forged = task.clone();
                forged.ideal = format!("{}x", task.ideal);
                assert!(
                    registry.certify_task(name, &forged).is_err(),
                    "{name} seed {seed} forged ideal certified"
                );
            }
        }
    }

    #[test]
    fn crosslingual_format_block_in_query_language() {
        let registry = Registry::with_builtins();
        let mut seen = [false; 3];
        for seed in 0..60u64 {
            let task = registry
                .generate_task("crosslingual-invariance-v2", seed, &Vec::new())
                .unwrap();
            let lang = task.meta("answer_form_language").unwrap();
            seen[LANGS.iter().position(|l| *l == lang).unwrap()] = true;
            let header = match lang {
                "ar" => "شكل الإجابة (بالضبط):",
                "de" => "ANTWORTFORM (genau):",
                _ => "ANSWER FORM (exact):",
            };
            assert!(task.prompt.starts_with(header), "seed {seed} lang {lang}");
            if lang != "en" {
                assert!(
                    !task.prompt.contains("ANSWER FORM (exact):"),
                    "seed {seed}: English format block on {lang} task"
                );
            }
        }
        assert!(seen.iter().all(|x| *x), "languages seen: {seen:?}");
    }

    #[test]
    fn mixed_format_block_trilingual_and_direct_construction() {
        let registry = Registry::with_builtins();
        let mut issued = 0usize;
        for seed in 0..60u64 {
            let task = match registry.generate_task("mixed-language-v2", seed, &Vec::new()) {
                Ok(task) => task,
                Err(e) => {
                    assert!(e.contains("shortcut gate"), "seed {seed}: {e}");
                    continue;
                }
            };
            issued += 1;
            assert_eq!(task.meta("construction_tries"), Some("1"), "seed {seed}");
            for header in [
                "شكل الإجابة (بالضبط):",
                "ANSWER FORM (exact):",
                "ANTWORTFORM (genau):",
            ] {
                assert_eq!(
                    task.prompt.matches(header).count(),
                    1,
                    "seed {seed} header {header}"
                );
            }
            if issued == 30 {
                break;
            }
        }
        assert_eq!(issued, 30);
        // Number-word tables are injective on 0..97 per language.
        for lang in 0..3 {
            let mut words: Vec<String> = (0..97).map(|n| mixed_num_word(n, lang)).collect();
            words.sort();
            words.dedup();
            assert_eq!(words.len(), 97, "lang {lang}");
        }
        // Meaning-sequence enumeration is non-empty and valid.
        for m in 4..=6 {
            let seqs = mixed_meaning_sequences(m);
            assert!(!seqs.is_empty(), "m={m}");
            for seq in &seqs {
                assert!([0, 1, 2].iter().all(|v| seq.contains(v)));
                assert!(seq.iter().filter(|v| **v == 2).count() >= 2);
                assert_ne!(seq.first(), seq.last());
            }
        }
    }

    #[test]
    fn mixed_certificate_roundtrip_many_seeds() {
        // Every v2 family's certificate must accept its own
        // generated tasks on many seeds (a certificate that
        // refuses its own generator aborts batteries loudly).
        for (name, ext) in [
            ("noise", &NoiseChannelV2 as &dyn TaskExtension),
            ("cross", &CrosslingualV2 as &dyn TaskExtension),
            ("distort", &DistortV2 as &dyn TaskExtension),
        ] {
            for seed in 0..200u64 {
                let task = ext.generate(seed, &Vec::new()).unwrap();
                assert!(
                    ext.verify_certificate(&task).unwrap(),
                    "{name} seed {seed} cert refused own task"
                );
            }
        }
        let ext = MixedLanguageV2;
        for seed in (0..300u64).chain([202612221908]) {
            let task = ext.generate(seed, &Vec::new()).unwrap();
            if !ext.verify_certificate(&task).unwrap() {
                let spec = mixed_parse(&task.prompt).unwrap();
                panic!(
                    "seed {seed} cert failed\nrender==prompt: {}\nideal: {} vs {}\nparsed: {spec:?}",
                    spec.render() == task.prompt,
                    spec.ideal(),
                    task.ideal
                );
            }
        }
    }

    #[test]
    fn distort_v2_has_no_acceptance_class() {
        let registry = Registry::with_builtins();
        let ext = DistortV2;
        for seed in [1u64, 7, 42] {
            let task = registry
                .generate_task("noise-distort-letter-v2", seed, &Vec::new())
                .unwrap();
            // A different distortion position is NOT legitimate.
            let spec = distort_parse(crate::fairness::strip_answer_form(
                "noise-distort-letter-v2",
                &task.prompt,
            ))
            .unwrap();
            let (p, g, r, k, q, s) = spec.params;
            let alt = distort_transform(&spec.query, ((p + 1) % spec.l, g, r, k, q, s), None);
            if alt != task.ideal {
                assert!(!ext.verdict_one_is_legitimate(&task, &alt));
                assert_eq!(
                    registry
                        .score_task("noise-distort-letter-v2", &task, &alt)
                        .unwrap()
                        .verdict,
                    0.0
                );
            }
        }
    }
}
