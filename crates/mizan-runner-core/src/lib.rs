//! Living pure logic extracted from the historical measurement
//! drivers in `rust/runs/*.py` and `rust/research/**/evaluate_external.py`
//! (worker D, 2026-12-26). The drivers themselves are one-off,
//! date/model/provider-bound run scripts and are NOT converted here;
//! only the reusable rules embedded in them are:
//!
//! * provider-failure classification (incident fix 2026-12-20:
//!   a 429/quota/5xx relay failure stops the run, never retries
//!   every task and never becomes a model zero) —
//!   `runs/sol_all_branches_20261220.py::is_provider_failure`,
//!   regression-tested by `runs/test_sol_all_branches_runner.py`;
//! * deterministic seed-selection policy (2026-12-21: known
//!   refusal classes advance the seed by a fixed +1000 step and
//!   are recorded; unknown errors fail closed) —
//!   `runs/distort_ladder_20261218.py::gen_with_seed_policy`,
//!   regression-tested by `runs/test_distort_ladder_seed_policy.py`;
//! * stratified (round-robin across families) execution order so
//!   a quota-stopped partial run stays a fair sample —
//!   `runs/final_rust_battery.py::stratified_order` (duplicated in
//!   `runs/retest_current_20261220.py`);
//! * colour-letter permutation of a symbol prompt and the matching
//!   reply involution — `permute_prompt` / `unpermute_reply` in the
//!   same two files;
//! * plain-grid reply extraction and scoring (`extract_grid`,
//!   `score_plain`), which `runs/muse_score.py` reuses through
//!   `final_rust_battery.score`;
//! * semantic-spec CLI argument construction (`semantic_args`);
//! * official-admission row rules (red/blue 2026-12-26):
//!   a provider-error row is admissible no-data only with
//!   provider-failure error text, explicit no-usage
//!   evidence and no reply/scored fields
//!   (`provider_error_row_admissible`, mirrored at admission
//!   in engine-cli leaderboard), and the previous-ideal
//!   order-leak measure (`previous_ideal_attack_hits`);
//! * precision/recall over edge sets and the excluded-directory
//!   file walk from `research/code-atlas-*/evaluate_external.py`
//!   (`pr`, `walk_files`). `truth_cargo_deps` is not ported: it
//!   needs a TOML parser, which the product Atlas crate already
//!   owns (`crates/mizan-atlas-tools/src/toml.rs`); re-implementing
//!   one here would be duplication, not conversion.
//!
//! Semantics mirror the Python originals exactly, including error
//! strings, and are differentially tested against them
//! (`../differential.py` + `src/bin/diff_check.rs`). Known
//! deliberate equivalences: Python `str.strip` also strips
//! \u{1c}..=\u{1f} and \u{85}; Rust `trim` does not. Grid replies
//! containing those control characters as edge whitespace would
//! differ; no shipped reply contains them.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

// ------------------------------------------------------------------
// Provider-failure classification (sol_all_branches_20261220.py:228)
// ------------------------------------------------------------------

pub const PROVIDER_FAILURE_MARKERS: [&str; 11] = [
    "429",
    "502",
    "503",
    "504",
    "rate limit",
    "too many requests",
    "quota",
    "service temporarily unavailable",
    "service unavailable",
    "bad gateway",
    "gateway timeout",
];

/// True when the provider/relay itself failed (rate limit, quota,
/// or 5xx outage). Such a failure stops the run with no retry;
/// remaining tasks stay unrun (no-data), never model zeros.
pub fn is_provider_failure(err: &str) -> bool {
    let low = err.to_lowercase();
    PROVIDER_FAILURE_MARKERS.iter().any(|m| low.contains(m))
}

/// Whether a result row may be admitted as provider-error
/// no-data at official leaderboard admission (red/blue
/// 2026-12-26: relabelling failures as provider errors gave
/// 100% on n=1). All three must hold: the error text
/// classifies as a provider failure, usage evidence says no
/// usage was consumed (`usage_present == Some(false)`; the
/// locked attrition rule counts empty-with-usage as a true
/// zero), and the row carries no reply/scored fields (a
/// failure with a reply is a scored row). Runners should
/// emit rows satisfying this; admission re-checks it and
/// additionally enforces exact-once coverage and an
/// attrition bound, which are batch properties, not row
/// properties.
pub fn provider_error_row_admissible(
    error: &str,
    usage_present: Option<bool>,
    has_reply_or_scores: bool,
) -> bool {
    is_provider_failure(error) && usage_present == Some(false) && !has_reply_or_scores
}

/// Previous-ideal attacker hits over a presentation order:
/// transitions where copying the previous task's ideal
/// would score verdict 1 on the next task. Returns
/// (hits, transitions). The consecutive-seed cross-lingual
/// order leaked 666/999; the shuffled presentation order
/// is 0 by construction whenever ideal frequencies allow.
pub fn previous_ideal_attack_hits(ideals_in_presentation_order: &[&str]) -> (usize, usize) {
    let transitions = ideals_in_presentation_order.len().saturating_sub(1);
    let hits = ideals_in_presentation_order
        .windows(2)
        .filter(|w| w[0] == w[1])
        .count();
    (hits, transitions)
}

// ------------------------------------------------------------------
// Seed-selection policy (distort_ladder_20261218.py:34)
// ------------------------------------------------------------------

pub const SEED_POLICY: &str = "advance-1000-recorded-v1";
pub const SEED_STEP: i64 = 1000;
pub const SEED_MAX_ATTEMPTS: usize = 100;

/// Known, skippable refusal classes; anything else is `None`
/// (fail closed: an unknown error must never be reseeded past).
pub fn refusal_class(message: &str) -> Option<&'static str> {
    if message.contains("one-letter distortion needs at least two alphabetic words") {
        Some("ineligible-entry")
    } else if message.contains("worked example would leak") {
        Some("example-leak-refusal")
    } else if message.contains("task refused admission to measurement") {
        Some("certificate-refusal")
    } else {
        None
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SkippedSeed {
    pub seed: i64,
    pub refusal_class: &'static str,
    /// The refusal message, stripped and truncated to 500 chars,
    /// exactly as the Python record stores it.
    pub reason: String,
}

/// Deterministic seed-selection policy: a refused seed advances by
/// a fixed +1000 step and every skip is recorded with its refusal
/// class — never silently, never cherry-picked. Unknown errors
/// propagate unchanged. `gen` is the generation call; its `Err`
/// string is the Python `RuntimeError` message.
pub fn gen_with_seed_policy<T, F>(
    name: &str,
    requested_seed: i64,
    params_repr: &str,
    mut gen: F,
) -> Result<(T, i64, Vec<SkippedSeed>), String>
where
    F: FnMut(i64) -> Result<T, String>,
{
    let mut seed = requested_seed;
    let mut skipped = Vec::new();
    for _ in 0..SEED_MAX_ATTEMPTS {
        match gen(seed) {
            Ok(g) => return Ok((g, seed, skipped)),
            Err(e) => match refusal_class(&e) {
                None => return Err(e),
                Some(cls) => {
                    skipped.push(SkippedSeed {
                        seed,
                        refusal_class: cls,
                        reason: e.trim().chars().take(500).collect(),
                    });
                    seed += SEED_STEP;
                }
            },
        }
    }
    Err(format!(
        "seed policy exhausted {SEED_MAX_ATTEMPTS} attempts from requested seed {requested_seed} ({name} {params_repr})"
    ))
}

// ------------------------------------------------------------------
// Stratified order (final_rust_battery.py::stratified_order)
// ------------------------------------------------------------------

/// Indices that interleave items round-robin across families, in
/// first-appearance family order (Python dict insertion order), so
/// any partial run is a fair stratified sample.
pub fn stratified_indices(families: &[&str]) -> Vec<usize> {
    let mut groups: Vec<(&str, Vec<usize>)> = Vec::new();
    for (i, fam) in families.iter().enumerate() {
        match groups.iter_mut().find(|(f, _)| f == fam) {
            Some((_, idx)) => idx.push(i),
            None => groups.push((fam, vec![i])),
        }
    }
    let mut ordered = Vec::with_capacity(families.len());
    let mut i = 0;
    while ordered.len() < families.len() {
        for (_, idx) in &groups {
            if i < idx.len() {
                ordered.push(idx[i]);
            }
        }
        i += 1;
    }
    ordered
}

// ------------------------------------------------------------------
// Colour-letter permutation (final_rust_battery.py::permute_prompt)
// ------------------------------------------------------------------

fn swap_colour(c: char) -> Option<char> {
    match c {
        'R' => Some('B'),
        'B' => Some('R'),
        'G' => Some('Y'),
        'Y' => Some('G'),
        _ => None,
    }
}

/// Swap colour letters R<->B, G<->Y wherever they occur as
/// standalone colour codes (not flanked by an ASCII letter).
/// Errors when the permutation would leave the prompt identical —
/// that was the historical byte-identical-prompt defect.
pub fn permute_prompt(prompt: &str) -> Result<String, String> {
    let chars: Vec<char> = prompt.chars().collect();
    let mut out = String::with_capacity(prompt.len());
    for (i, &c) in chars.iter().enumerate() {
        let prev_letter = i > 0 && chars[i - 1].is_ascii_alphabetic();
        let next_letter = i + 1 < chars.len() && chars[i + 1].is_ascii_alphabetic();
        match swap_colour(c) {
            Some(s) if !prev_letter && !next_letter => out.push(s),
            _ => out.push(c),
        }
    }
    if out == prompt {
        return Err("permuted prompt is identical to prompt_symbol".to_string());
    }
    Ok(out)
}

/// Apply the same involution to a reply: colour letters sit at
/// even character positions of each symbol-format line. Mirrors
/// the Python `range(0, len(chars) - 1, 2)` exactly, including
/// its quirk: a colour letter in the final position of an
/// odd-length line is never swapped (symbol-format lines are
/// even-length cell pairs, so this cannot arise on valid replies).
pub fn unpermute_reply(reply: &str) -> String {
    reply
        .split('\n')
        .map(|line| {
            let n = line.chars().count();
            line.chars()
                .enumerate()
                .map(|(i, c)| {
                    if i % 2 == 0 && i + 1 < n {
                        swap_colour(c).unwrap_or(c)
                    } else {
                        c
                    }
                })
                .collect::<String>()
        })
        .collect::<Vec<_>>()
        .join("\n")
}

// ------------------------------------------------------------------
// Plain-grid extraction and scoring (final_rust_battery.py)
// ------------------------------------------------------------------

/// Strip code fences / surrounding lines that cannot be grid rows.
pub fn extract_grid(reply: &str) -> Vec<String> {
    reply
        .trim()
        .split('\n')
        .map(|l| l.trim_end().to_string())
        .filter(|l| !l.trim().starts_with("```"))
        .collect()
}

#[derive(Debug, Clone, PartialEq)]
pub struct PlainScore {
    pub verdict: f64,
    pub content_score: f64,
    pub content_error_rate: f64,
    pub form_error_rate: f64,
    pub exact_ideal: bool,
    pub semantic_class: &'static str,
}

/// Score a plain (character-grid) reply against the proven ideal
/// rows. Verdict is 1.0 iff the extracted lines equal the ideal
/// exactly; content and form error are reported separately.
pub fn score_plain(ideal: &[String], width: usize, height: usize, reply: &str) -> PlainScore {
    let lines = extract_grid(reply);
    let mut form_issues: usize = 0;
    if lines.len() != height {
        form_issues += lines.len().abs_diff(height);
    }
    let mut matched: usize = 0;
    let total = width * height;
    for y in 0..height {
        let line: Vec<char> = lines
            .get(y)
            .map(|l| l.chars().collect())
            .unwrap_or_default();
        if line.len() != width {
            form_issues += 1;
        }
        let ideal_row: Vec<char> = ideal
            .get(y)
            .map(|l| l.chars().collect())
            .unwrap_or_default();
        for x in 0..width {
            if line.get(x).is_some() && line.get(x) == ideal_row.get(x) {
                matched += 1;
            }
        }
    }
    let exact = lines == ideal;
    let content_err = 1.0 - matched as f64 / total as f64;
    let form_err = (form_issues as f64 / height.max(1) as f64).min(1.0);
    let semantic_class = if exact {
        "correct-perfect"
    } else if content_err <= 0.10 {
        "correct-imperfect"
    } else if content_err >= 0.9 {
        "undecodable"
    } else {
        "wrong-imperfect"
    };
    PlainScore {
        verdict: if exact { 1.0 } else { 0.0 },
        content_score: matched as f64 / total as f64,
        content_error_rate: content_err,
        form_error_rate: form_err,
        exact_ideal: exact,
        semantic_class,
    }
}

// ------------------------------------------------------------------
// Semantic-spec CLI args (final_rust_battery.py::semantic_args)
// ------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SemanticSpec {
    Arithmetic { a: i64, b: i64, op: String },
    Glyph { ch: String },
    Word { word: String },
}

pub fn semantic_args(spec: &SemanticSpec) -> Vec<String> {
    match spec {
        SemanticSpec::Arithmetic { a, b, op } => vec![
            "semantic".into(),
            "--kind".into(),
            "arithmetic".into(),
            "--a".into(),
            a.to_string(),
            "--b".into(),
            b.to_string(),
            "--op".into(),
            op.clone(),
        ],
        SemanticSpec::Glyph { ch } => vec![
            "semantic".into(),
            "--kind".into(),
            "glyph".into(),
            "--ch".into(),
            ch.clone(),
        ],
        SemanticSpec::Word { word } => vec![
            "semantic".into(),
            "--kind".into(),
            "word".into(),
            "--word".into(),
            word.clone(),
        ],
    }
}

// ------------------------------------------------------------------
// Atlas external evaluation helpers (evaluate_external.py)
// ------------------------------------------------------------------

pub const WALK_EXCLUDE: [&str; 4] = [".git", "target", ".lake", "node_modules"];

/// Sorted relative paths of files under `root` whose name ends
/// with `suffix`, never descending into excluded directories.
pub fn walk_files(root: &Path, suffix: &str) -> Vec<String> {
    fn rec(dir: &Path, root: &Path, suffix: &str, out: &mut Vec<String>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path: PathBuf = entry.path();
            let name = entry.file_name().to_string_lossy().into_owned();
            if path.is_dir() {
                if !WALK_EXCLUDE.contains(&name.as_str()) {
                    rec(&path, root, suffix, out);
                }
            } else if name.ends_with(suffix) {
                if let Ok(rel) = path.strip_prefix(root) {
                    out.push(rel.to_string_lossy().replace('\\', "/"));
                }
            }
        }
    }
    let mut out = Vec::new();
    rec(root, root, suffix, &mut out);
    out.sort();
    out
}

#[derive(Debug, Clone, PartialEq)]
pub struct PrecisionRecall {
    pub truth: usize,
    pub got: usize,
    pub tp: usize,
    pub fp: usize,
    pub fn_: usize,
    /// Rounded to 4 decimals, ties-to-even, as Python `round`.
    pub precision: Option<f64>,
    pub recall: Option<f64>,
    pub fp_examples: Vec<(String, String, String)>,
    pub fn_examples: Vec<(String, String, String)>,
}

fn round4(x: f64) -> f64 {
    (x * 10000.0).round_ties_even() / 10000.0
}

/// Precision/recall of `got` against `truth` edge triples.
/// `example_limit` is 5 in the generalization script and 8 in the
/// zk script — the one behavioural difference between the copies.
pub fn precision_recall(
    truth: &BTreeSet<(String, String, String)>,
    got: &BTreeSet<(String, String, String)>,
    example_limit: usize,
) -> PrecisionRecall {
    let tp = truth.intersection(got).count();
    PrecisionRecall {
        truth: truth.len(),
        got: got.len(),
        tp,
        fp: got.difference(truth).count(),
        fn_: truth.difference(got).count(),
        precision: if got.is_empty() {
            None
        } else {
            Some(round4(tp as f64 / got.len() as f64))
        },
        recall: if truth.is_empty() {
            None
        } else {
            Some(round4(tp as f64 / truth.len() as f64))
        },
        fp_examples: got.difference(truth).take(example_limit).cloned().collect(),
        fn_examples: truth.difference(got).take(example_limit).cloned().collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Mirrors runs/test_sol_all_branches_runner.py::test_classifier.
    #[test]
    fn provider_failure_classifier() {
        for err in [
            "HTTP Error 503: unavailable",
            "quota exceeded",
            "502 Bad Gateway",
        ] {
            assert!(is_provider_failure(err), "{err}");
        }
        for err in ["non-json rc=1", "scorer exploded"] {
            assert!(!is_provider_failure(err), "{err}");
        }
    }

    // Mirrors runs/test_distort_ladder_seed_policy.py.
    #[test]
    fn seed_policy_no_refusal_no_skip() {
        let (g, seed, skipped) =
            gen_with_seed_policy("noise-distort-letter", 93100, "{}", Ok::<_, String>).unwrap();
        assert_eq!((g, seed, skipped.len()), (93100, 93100, 0));
    }

    #[test]
    fn seed_policy_known_refusals_recorded_fixed_step() {
        let msgs = [
            "gen: one-letter distortion needs at least two alphabetic words",
            "error: task refused admission to measurement: prompt contains engine-private metadata \"plain_question\"",
            "worked example would leak the plain question",
        ];
        let mut calls = 0;
        let (_, seed, skipped) = gen_with_seed_policy("noise-distort-letter", 234, "{}", |s| {
            calls += 1;
            if calls <= 3 {
                Err(msgs[calls - 1].to_string())
            } else {
                Ok(s)
            }
        })
        .unwrap();
        assert_eq!(seed, 3234);
        assert_eq!(
            skipped.iter().map(|k| k.refusal_class).collect::<Vec<_>>(),
            [
                "ineligible-entry",
                "certificate-refusal",
                "example-leak-refusal"
            ]
        );
        assert_eq!(
            skipped.iter().map(|k| k.seed).collect::<Vec<_>>(),
            [234, 1234, 2234]
        );
    }

    #[test]
    fn seed_policy_unknown_error_fails_closed() {
        let r = gen_with_seed_policy::<i64, _>("noise-distort-letter", 1, "{}", |_| {
            Err("gen: binary exploded".into())
        });
        assert!(r.unwrap_err().contains("binary exploded"));
    }

    #[test]
    fn seed_policy_exhaustion_is_loud() {
        let r = gen_with_seed_policy::<i64, _>("distort", 5, "{'a': 1}", |_| {
            Err("worked example would leak".into())
        });
        assert_eq!(
            r.unwrap_err(),
            "seed policy exhausted 100 attempts from requested seed 5 (distort {'a': 1})"
        );
    }

    #[test]
    fn permute_is_involution_and_rejects_identity() {
        let p = "legend R=red B=blue G=green Y=yellow, grid R* B. RED";
        let q = permute_prompt(p).unwrap();
        assert_eq!(q, "legend B=red R=blue Y=green G=yellow, grid B* R. RED");
        assert_eq!(permute_prompt(&q).unwrap(), p);
        assert!(permute_prompt("no colours here").is_err());
        assert_eq!(unpermute_reply("R*B.\nG.Y*"), "B*R.\nY.G*");
    }

    #[test]
    fn stratified_round_robin() {
        let fams = ["a", "a", "a", "b", "b", "c"];
        assert_eq!(stratified_indices(&fams), [0, 3, 5, 1, 4, 2]);
        assert_eq!(stratified_indices(&[]), Vec::<usize>::new());
    }

    #[test]
    fn plain_score_exact_and_classes() {
        let ideal = vec!["AB".to_string(), "CD".to_string()];
        let s = score_plain(&ideal, 2, 2, "```\nAB\nCD\n```");
        assert_eq!(s.verdict, 1.0);
        assert_eq!(s.semantic_class, "correct-perfect");
        let s = score_plain(&ideal, 2, 2, "XX\nXX");
        assert_eq!(s.content_error_rate, 1.0);
        assert_eq!(s.semantic_class, "undecodable");
    }

    #[test]
    fn provider_error_row_admissible_needs_proof() {
        assert!(provider_error_row_admissible(
            "503 service unavailable",
            Some(false),
            false
        ));
        // Relabelled failure: error text is not a provider failure.
        assert!(!provider_error_row_admissible(
            "model answered wrongly",
            Some(false),
            false
        ));
        // No usage evidence, or usage consumed: not no-data.
        assert!(!provider_error_row_admissible("503", None, false));
        assert!(!provider_error_row_admissible("503", Some(true), false));
        // Carrying a reply/scores: a scored row, not no-data.
        assert!(!provider_error_row_admissible("503", Some(false), true));
    }

    #[test]
    fn previous_ideal_attack_hits_counts_adjacent_equal() {
        // Ideal triples, the old cross-lingual order shape.
        assert_eq!(
            previous_ideal_attack_hits(&["a", "a", "a", "b", "b", "b"]),
            (4, 5)
        );
        assert_eq!(previous_ideal_attack_hits(&["a", "b", "a", "b"]), (0, 3));
        assert_eq!(previous_ideal_attack_hits(&[]), (0, 0));
        assert_eq!(previous_ideal_attack_hits(&["a"]), (0, 0));
    }
}
