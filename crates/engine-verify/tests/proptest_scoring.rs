//! Property-based tests for the scoring core (`engine-verify`).
//!
//! Tool: proptest (`Cargo.toml` requires `proptest = "1"`;
//! the local lockfile resolved 1.12.0, but `Cargo.lock` is
//! git-ignored, so a fresh clone may resolve another 1.x).
//! Its authors offer it under either MIT or Apache-2.0; that
//! choice applies to proptest only, and Mizan itself is
//! Apache-2.0 only.
//! It is a **dev-dependency of this crate only**
//! (default-features off; `std` + `handle-panics`), so the
//! engine runtime stays std-only and no proptest code is ever
//! linked into the shipped binary/library. Its transitive
//! dev-dependencies are likewise MIT/Apache-2.0 (r-efi offers
//! MIT OR Apache-2.0 OR LGPL-2.1-or-later; the MIT/Apache
//! option is the one relied on).
//!
//! Each property runs thousands of generated cases (the
//! `with_cases` count on each `proptest!` block; 2048-4096).
//! `PROPTEST_CASES` in the environment overrides the count for
//! a deeper local run. A failure shrinks to a minimal
//! counterexample and proptest persists the seed in
//! `proptest_scoring.proptest-regressions` next to this file;
//! commit that file if it ever appears.
//!
//! What is generated, and why:
//!
//! * **Valid profiles** only (finite, non-negative weights,
//!   known rule/form kinds, non-empty name): the invariants
//!   are stated for valid profiles; invalid ones are rejected
//!   by `validate`/`from_json` (unit-tested in `scoring.rs`).
//!   Weights include 0, quarter steps, large values, 1e12 and
//!   subnormal-tiny values so float edges are exercised.
//! * **Coherent violations**: counts a real verifier result
//!   could produce, satisfying every relation
//!   `Violations::validate` checks
//!   (`content_cells_matching + cell_mismatches == cells_total`,
//!   `form_issue_count` = sum of the per-kind form map, rule
//!   violations + contentful rules <= `rules_total`, known
//!   kinds only, `form_denominator >= 1`), with a mode bias
//!   that forces the exact ideal regularly -- unbiased random
//!   counts almost never hit it, and the exact-ideal
//!   invariants are the point.
//! * **Raw violations**: every field independent (totals may
//!   disagree with counts, unknown kind keys, a form map that
//!   disagrees with `form_issue_count`, zero form
//!   denominator). Since the 2026-12-20 consistency contract
//!   these are adversarial inputs, not scorable counts:
//!   contradictory raw values must be rejected loudly by
//!   `score_violations`, must never read as `exact_ideal`,
//!   and must never take the full grade -- even when every
//!   field exactness used to read is zero (mode 0 below).
//!   The rare raw draw that happens to be consistent must
//!   still satisfy the full fixed-core invariants. The old
//!   form-map asymmetry (map ignored, count read) is pinned
//!   as *rejected* by a deterministic edge-case test below.
//! * **Parser inputs**: arbitrary Unicode, a JSON/answer
//!   alphabet soup, structured templates with a random token
//!   in one slot, and (2026-12-20 audit) structured near-valid
//!   answers/profiles. Soup alone measured 0 blocks in 2000
//!   word-format answers and 4/4000 accepted profile JSONs:
//!   the accepted/clean branches were nearly dead. The
//!   `strategy_coverage_counts` test below pins floors for
//!   every branch so they cannot silently starve again.
//!   Strings are length-bounded (<= 384 chars) so thousands
//!   of cases stay fast; unbounded-depth nesting is covered
//!   deterministically below (it used to overflow the stack:
//!   the profile JSON parser now caps nesting at 128).
//!   Answer dimensions are positive and bounded (1..=24):
//!   a `Drawing` requires positive dimensions (Python
//!   parity; zero width/height panics in `Drawing::new`, as
//!   this suite's first run confirmed), and the parser
//!   allocates a `width * height` grid, so dimensions are a
//!   caller contract, not parser input. Totality is over
//!   the answer *text*, given a valid task shape.

use engine_core::blocks::is_valid_token;
use engine_core::program::RULE_KINDS;
use engine_verify::scoring::{
    score_violations, Ordering, ScoringProfile, Violations, FORM_ISSUE_KINDS, NON_IDEAL_CAP,
};
use engine_verify::verify::{parse_answer_text, parse_symbol_answer};
use proptest::prelude::*;
use std::collections::BTreeMap;

// ---------------------------------------------------------------------------
// Strategies
// ---------------------------------------------------------------------------

/// A valid profile weight: finite and non-negative, with zero,
/// ordinary, huge and tiny values all represented.
fn weight() -> impl Strategy<Value = f64> {
    prop_oneof![
        4 => Just(0.0),
        8 => (0u32..=400).prop_map(|n| f64::from(n) / 4.0),
        2 => (0u32..=1_000_000).prop_map(f64::from),
        1 => Just(1e12),
        1 => Just(1e-12),
        1 => Just(f64::MIN_POSITIVE),
    ]
}

fn rule_kind_weights() -> impl Strategy<Value = BTreeMap<String, f64>> {
    prop::collection::vec((0usize..RULE_KINDS.len(), weight()), 0..=RULE_KINDS.len()).prop_map(
        |entries| {
            entries
                .into_iter()
                .map(|(i, w)| (RULE_KINDS[i].to_string(), w))
                .collect()
        },
    )
}

fn form_kind_weights() -> impl Strategy<Value = BTreeMap<String, f64>> {
    prop::collection::vec(
        (0usize..FORM_ISSUE_KINDS.len(), weight()),
        0..=FORM_ISSUE_KINDS.len(),
    )
    .prop_map(|entries| {
        entries
            .into_iter()
            .map(|(i, w)| (FORM_ISSUE_KINDS[i].to_string(), w))
            .collect()
    })
}

/// A profile that always passes `ScoringProfile::validate`.
fn valid_profile() -> impl Strategy<Value = ScoringProfile> {
    let name = prop::collection::vec(
        prop::sample::select(vec!['a', 'b', 'Z', '0', ' ', '_', '-', 'é']),
        0..16usize,
    )
    .prop_map(|chars| format!("p{}", chars.into_iter().collect::<String>()));
    (
        name,
        weight(),
        weight(),
        rule_kind_weights(),
        weight(),
        form_kind_weights(),
        weight(),
        any::<bool>(),
        any::<bool>(),
        any::<bool>(),
    )
        .prop_map(
            |(
                name,
                cell_weight,
                rule_weight,
                rule_kind_weights,
                form_weight,
                form_kind_weights,
                semantic_weight,
                count_form,
                rule_first,
                normalize,
            )| ScoringProfile {
                name,
                cell_weight,
                rule_weight,
                rule_kind_weights,
                form_weight,
                form_kind_weights,
                semantic_weight,
                count_form,
                ordering: if rule_first {
                    Ordering::RuleFirst
                } else {
                    Ordering::CellFirst
                },
                normalize,
            },
        )
}

fn rule_entries(max_count: usize) -> impl Strategy<Value = BTreeMap<String, usize>> {
    prop::collection::vec(
        (0usize..RULE_KINDS.len(), 0usize..=max_count),
        0..=RULE_KINDS.len(),
    )
    .prop_map(|entries| {
        entries
            .into_iter()
            .map(|(i, n)| (RULE_KINDS[i].to_string(), n))
            .collect()
    })
}

fn form_entries(max_count: usize) -> impl Strategy<Value = BTreeMap<String, usize>> {
    prop::collection::vec(
        (0usize..FORM_ISSUE_KINDS.len(), 0usize..=max_count),
        0..=FORM_ISSUE_KINDS.len(),
    )
    .prop_map(|entries| {
        entries
            .into_iter()
            .map(|(i, n)| (FORM_ISSUE_KINDS[i].to_string(), n))
            .collect()
    })
}

/// Violations a real verifier result could produce: every
/// `Violations::validate` relation holds by construction.
/// Mode 0 forces the exact ideal, mode 1 forces exactly one
/// flaw class, other modes are unconstrained coherent counts.
fn coherent_violations() -> impl Strategy<Value = Violations> {
    (
        0u8..8,
        0usize..=2000, // cells_total
        0usize..=2000, // mismatch raw, clamped to cells_total
        0usize..=64,   // rules_total
        rule_entries(8),
        0usize..=64, // contentful raw, clamped below
        form_entries(8),
        1usize..=128, // form_denominator (>= 1 by contract)
        prop::option::of(any::<bool>()),
    )
        .prop_map(
            |(
                mode,
                cells_total,
                mismatch_raw,
                rules_total,
                mut rule_violations,
                contentful_raw,
                mut form_violations,
                form_denominator,
                mut semantic_correct,
            )| {
                let mut cell_mismatches = mismatch_raw.min(cells_total);
                match mode {
                    0 => {
                        // Exact ideal.
                        cell_mismatches = 0;
                        for n in rule_violations.values_mut() {
                            *n = 0;
                        }
                        form_violations.clear();
                        if semantic_correct == Some(false) {
                            semantic_correct = Some(true);
                        }
                    }
                    1 => {
                        // One flaw class only: a form issue on an
                        // otherwise exact reply (content perfect,
                        // form flawed -- verdict must still be 0).
                        cell_mismatches = 0;
                        for n in rule_violations.values_mut() {
                            *n = 0;
                        }
                        form_violations.clear();
                        form_violations.insert("trailing_period".to_string(), 1);
                        if semantic_correct == Some(false) {
                            semantic_correct = None;
                        }
                    }
                    _ => {}
                }
                // Rule violations + contentful rules satisfied
                // are disjoint subsets of the task's rules:
                // trim the generated rule counts to fit
                // `rules_total`, then clamp contentful to the
                // remaining headroom. (The pre-2026-12-20
                // generator clamped contentful alone, so the
                // sum could exceed `rules_total` -- counts no
                // verifier could produce, now rejected.)
                let mut rule_budget = rules_total;
                for n in rule_violations.values_mut() {
                    *n = (*n).min(rule_budget);
                    rule_budget -= *n;
                }
                let form_issue_count = form_violations.values().sum();
                Violations {
                    cell_mismatches,
                    cells_total,
                    content_cells_matching: cells_total - cell_mismatches,
                    rule_violations,
                    rules_total,
                    contentful_rules_satisfied: contentful_raw.min(rule_budget),
                    form_violations,
                    form_issue_count,
                    form_denominator,
                    semantic_correct,
                }
            },
        )
}

/// Every field independent, including unknown kind keys and a
/// form map that may disagree with `form_issue_count`. Mode 0
/// forces the components exactness used to read (only those)
/// to their ideal values, leaving totals/maps arbitrary: the
/// audit shape that once scored exact + 1.0, now required to
/// be rejected and never exact whenever it is contradictory.
fn raw_violations() -> impl Strategy<Value = Violations> {
    let rule_key = prop_oneof![
        prop::sample::select(RULE_KINDS.to_vec()).prop_map(str::to_string),
        Just("bogus_rule_kind".to_string()),
    ];
    let form_key = prop_oneof![
        prop::sample::select(FORM_ISSUE_KINDS.to_vec()).prop_map(str::to_string),
        Just("bogus_form_kind".to_string()),
    ];
    let raw_rule_entries = prop::collection::vec((rule_key, 0usize..=20), 0..=12usize)
        .prop_map(|entries| entries.into_iter().collect::<BTreeMap<_, _>>());
    let raw_form_entries = prop::collection::vec((form_key, 0usize..=20), 0..=12usize)
        .prop_map(|entries| entries.into_iter().collect::<BTreeMap<_, _>>());
    (
        0u8..8,
        0usize..=5000, // cell_mismatches
        0usize..=5000, // cells_total
        0usize..=5000, // content_cells_matching
        raw_rule_entries,
        0usize..=5000, // rules_total
        0usize..=5000, // contentful_rules_satisfied
        raw_form_entries,
        0usize..=5000, // form_issue_count, independent of the map
        0usize..=5000, // form_denominator
        prop::option::of(any::<bool>()),
    )
        .prop_map(
            |(
                mode,
                mut cell_mismatches,
                cells_total,
                content_cells_matching,
                mut rule_violations,
                rules_total,
                contentful_rules_satisfied,
                form_violations,
                mut form_issue_count,
                form_denominator,
                mut semantic_correct,
            )| {
                if mode == 0 {
                    cell_mismatches = 0;
                    for n in rule_violations.values_mut() {
                        *n = 0;
                    }
                    form_issue_count = 0;
                    if semantic_correct == Some(false) {
                        semantic_correct = None;
                    }
                }
                Violations {
                    cell_mismatches,
                    cells_total,
                    content_cells_matching,
                    rule_violations,
                    rules_total,
                    contentful_rules_satisfied,
                    form_violations,
                    form_issue_count,
                    form_denominator,
                    semantic_correct,
                }
            },
        )
}

/// The fixed-core verdict as the engine issues it.
fn verdict() -> impl Strategy<Value = f64> {
    prop_oneof![Just(0.0), Just(1.0)]
}

/// Arbitrary text for the profile parser: Unicode soup, JSON
/// alphabet soup, and structured templates with one random
/// token slot (the last reaches accepted profiles regularly).
fn profile_json_text() -> impl Strategy<Value = String> {
    let json_alphabet: Vec<char> = "{}[]\",:0123456789.eE+-truefalsncel_wight \n\t\\u"
        .chars()
        .collect();
    let token_alphabet: Vec<char> = "0123456789.eE+-infNaNtruefals_cellwight\"{} "
        .chars()
        .collect();
    let structured = (
        0u8..4,
        prop::collection::vec(prop::sample::select(token_alphabet), 0..=48usize),
    )
        .prop_map(|(template, chars)| {
            let token: String = chars.into_iter().collect();
            match template {
                0 => format!("{{\"cell_weight\":{token}}}"),
                1 => format!("{{\"name\":\"{token}\",\"rule_weight\":{token}}}"),
                2 => format!("{{\"ordering\":\"{token}\",\"normalize\":{token}}}"),
                _ => format!("{{\"rule_kind_weights\":{{\"symmetry\":{token}}}}}"),
            }
        });
    // Near-valid profiles: every field well-formed except one
    // slot drawn from valid and invalid values, so the Ok
    // branch (validate + round-trip) is exercised regularly,
    // not 4 times in 4000.
    let validish = (
        0u8..4,
        prop::sample::select(vec![
            "0", "1", "2.5", "1e3", "0.25", "-1", "1e999", "NaN", "true",
        ]),
    )
        .prop_map(|(template, token)| match template {
            0 => format!("{{\"cell_weight\":{token},\"rule_weight\":2}}"),
            1 => format!("{{\"name\":\"audit\",\"form_weight\":{token}}}"),
            2 => format!("{{\"rule_kind_weights\":{{\"symmetry\":{token}}},\"normalize\":true}}"),
            _ => format!("{{\"semantic_weight\":{token},\"count_form\":false}}"),
        });
    prop_oneof![
        2 => prop::collection::vec(any::<char>(), 0..=384usize)
            .prop_map(|chars| chars.into_iter().collect::<String>()),
        4 => prop::collection::vec(prop::sample::select(json_alphabet), 0..=384usize)
            .prop_map(|chars| chars.into_iter().collect::<String>()),
        2 => structured,
        3 => validish,
    ]
}

/// Arbitrary text for the answer parsers: Unicode soup and
/// answer-format alphabet soup (delimiters, colour names and
/// letters, symbols, line breaks).
fn answer_text() -> impl Strategy<Value = String> {
    let alphabet: Vec<char> = "redbluegreen=*,.#\n\r\t RBXW019é".chars().collect();
    // Structured near-valid grids, both formats: soup alone
    // produced 0 blocks in 2000 word-format parses (the
    // "red=*" sequence essentially never occurs by chance),
    // so every block assertion was vacuous. Valid-only small
    // grids reach the clean branch; mixed grids reach
    // rejected cells.
    let word_valid = (
        1usize..=4,
        prop::collection::vec(prop::sample::select(vec!["red=*", "blue=#", "."]), 16usize),
    )
        .prop_map(|(size, cells)| {
            cells[..size * size]
                .chunks(size)
                .map(|row| row.join(","))
                .collect::<Vec<_>>()
                .join("\n")
        });
    let word_mixed = prop::collection::vec(
        prop::collection::vec(
            prop::sample::select(vec!["red=*", "blue=#", ".", "pink=*", "red=@"]),
            1..=8usize,
        ),
        1..=8usize,
    )
    .prop_map(|rows| {
        rows.iter()
            .map(|row| row.join(","))
            .collect::<Vec<_>>()
            .join("\n")
    });
    let symbol_valid = (
        1usize..=4,
        prop::collection::vec(prop::sample::select(vec!["R*", "B#", ".."]), 16usize),
    )
        .prop_map(|(size, cells)| {
            cells[..size * size]
                .chunks(size)
                .map(|row| row.concat())
                .collect::<Vec<_>>()
                .join("\n")
        });
    let symbol_mixed = prop::collection::vec(
        prop::collection::vec(
            prop::sample::select(vec!["R*", "B#", "..", "P*", "R@"]),
            1..=8usize,
        ),
        1..=8usize,
    )
    .prop_map(|rows| {
        rows.iter()
            .map(|row| row.concat())
            .collect::<Vec<_>>()
            .join("\n")
    });
    prop_oneof![
        2 => prop::collection::vec(any::<char>(), 0..=384usize)
            .prop_map(|chars| chars.into_iter().collect::<String>()),
        4 => prop::collection::vec(prop::sample::select(alphabet), 0..=384usize)
            .prop_map(|chars| chars.into_iter().collect::<String>()),
        2 => word_valid,
        1 => word_mixed,
        2 => symbol_valid,
        1 => symbol_mixed,
    ]
}

// ---------------------------------------------------------------------------
// 1. score_violations invariants (raw violations, valid profile)
// ---------------------------------------------------------------------------

proptest! {
    #![proptest_config(ProptestConfig::with_cases(4096))]

    /// Fixed core under any valid profile and any raw
    /// violation counts. Contradictory counts (the common
    /// raw draw) are rejected loudly, are never exact, and
    /// get no score at all -- in particular never the full
    /// grade, whatever the verdict. A raw draw that happens
    /// to be consistent scores under the full invariants:
    /// verdict passes through untouched, penalty is a
    /// non-negative non-NaN number, relative score lies in
    /// [0, 1], and 1.0 is reached exactly by the exact ideal.
    #[test]
    fn prop_score_violations_invariants(
        violations in raw_violations(),
        profile in valid_profile(),
        // Mostly the real verdicts, sometimes an arbitrary
        // finite value: passthrough must not depend on it.
        verdict in prop_oneof![6 => verdict(), 1 => -10.0f64..10.0],
    ) {
        if let Err(why) = violations.validate() {
            prop_assert!(
                why.contains("inconsistent violations"),
                "rejection must name the contradiction: {why}"
            );
            prop_assert!(!violations.exact_ideal());
            let err = score_violations(verdict, &violations, &profile)
                .expect_err("contradictory violations must not score");
            prop_assert!(
                err.contains("inconsistent violations"),
                "scoring rejection must be loud: {err}"
            );
            return Ok(());
        }
        let scored = score_violations(verdict, &violations, &profile)
            .expect("valid profile + consistent violations must score");
        prop_assert_eq!(scored.verdict, verdict);
        prop_assert_eq!(&scored.profile_name, &profile.name);
        prop_assert!(!scored.penalty.is_nan());
        prop_assert!(scored.penalty >= 0.0, "penalty {}", scored.penalty);
        prop_assert!(!scored.relative_score.is_nan());
        prop_assert!(
            (0.0..=1.0).contains(&scored.relative_score),
            "relative {}",
            scored.relative_score
        );
        prop_assert_eq!(scored.exact_ideal, violations.exact_ideal());
        // Full grade reserved for the exact ideal, both ways.
        prop_assert_eq!(scored.relative_score == 1.0, scored.exact_ideal);
        if scored.exact_ideal {
            prop_assert_eq!(scored.relative_score, 1.0);
        } else {
            prop_assert!(scored.relative_score <= NON_IDEAL_CAP);
        }
        // Closeness key: verdict first, then the profile's
        // ordering components, form negated or dropped.
        let form_component = if profile.count_form {
            -(violations.form_issue_count as i64)
        } else {
            0
        };
        let (second, third) = match profile.ordering {
            Ordering::CellFirst => (
                violations.content_cells_matching as i64,
                violations.contentful_rules_satisfied as i64,
            ),
            Ordering::RuleFirst => (
                violations.contentful_rules_satisfied as i64,
                violations.content_cells_matching as i64,
            ),
        };
        prop_assert_eq!(
            scored.closeness_key,
            (verdict, second, third, form_component)
        );
    }

    /// Coherent violations always validate and always score
    /// (the generator must never drift back into producing
    /// counts no verifier could emit). The exact ideal pays
    /// no penalty under any valid profile, a zero penalty on
    /// a non-exact reply still cannot reach the full grade
    /// (it sits exactly at the non-ideal cap), and the full
    /// fixed-core bounds hold on every coherent draw -- this
    /// is where those bounds get their dense coverage, since
    /// consistent raw draws are rare by construction.
    #[test]
    fn prop_coherent_exact_ideal_penalty_zero(
        violations in coherent_violations(),
        profile in valid_profile(),
    ) {
        prop_assert!(violations.validate().is_ok());
        let verdict = if violations.exact_ideal() { 1.0 } else { 0.0 };
        let scored = score_violations(verdict, &violations, &profile).unwrap();
        prop_assert_eq!(scored.verdict, verdict);
        prop_assert_eq!(scored.exact_ideal, violations.exact_ideal());
        prop_assert!(!scored.penalty.is_nan() && scored.penalty >= 0.0);
        prop_assert!((0.0..=1.0).contains(&scored.relative_score));
        prop_assert_eq!(scored.relative_score == 1.0, scored.exact_ideal);
        if violations.exact_ideal() {
            prop_assert_eq!(scored.penalty, 0.0);
            prop_assert_eq!(scored.relative_score, 1.0);
        } else {
            prop_assert!(scored.relative_score <= NON_IDEAL_CAP);
            if scored.penalty == 0.0 {
                prop_assert_eq!(scored.relative_score, NON_IDEAL_CAP);
            }
        }
    }

    /// The audit shape at full strength: raw counts whose
    /// exactness-read fields are all zero (mode 0 of the raw
    /// generator, plus every other raw draw) must never be
    /// exact and never perfect when contradictory -- not at
    /// verdict 1.0, not under any valid profile. Rejection
    /// is the only outcome; there is no score to read 1.0
    /// from.
    #[test]
    fn prop_raw_contradictory_never_exact_never_perfect(
        violations in raw_violations(),
        profile in valid_profile(),
        verdict in verdict(),
    ) {
        match violations.validate() {
            Err(_) => {
                prop_assert!(!violations.exact_ideal());
                prop_assert!(score_violations(verdict, &violations, &profile).is_err());
            }
            Ok(()) => {
                let scored = score_violations(verdict, &violations, &profile).unwrap();
                prop_assert_eq!(scored.relative_score == 1.0, violations.exact_ideal());
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 2. Monotonicity: more violations never help
// ---------------------------------------------------------------------------

proptest! {
    #![proptest_config(ProptestConfig::with_cases(4096))]

    /// Increasing cell mismatches, one rule kind's violations,
    /// one form kind's issues, or flipping the semantic answer
    /// to wrong -- same totals, same profile -- never raises
    /// the relative score, never lowers the penalty, and never
    /// improves the closeness key. The worsened kind's entry
    /// is pre-inserted (at 0) in the base so both penalties
    /// sum the same key set in the same order: the comparison
    /// isolates the increased component, float-exactly.
    #[test]
    fn prop_monotonicity_worsening_never_helps(
        mut base in coherent_violations(),
        profile in valid_profile(),
        component in 0u8..4,
        delta in 1usize..=32,
        rule_kind in 0usize..RULE_KINDS.len(),
        form_kind in 0usize..FORM_ISSUE_KINDS.len(),
    ) {
        // Semantic worsening must be a real change: if the
        // base is already semantically wrong, "flipping" it
        // was a no-op (measured 90/500 semantic cases) and
        // every assertion compared a value with itself.
        if component == 3 && base.semantic_correct == Some(false) {
            base.semantic_correct = None;
        }
        base.rule_violations
            .entry(RULE_KINDS[rule_kind].to_string())
            .or_insert(0);
        base.form_violations
            .entry(FORM_ISSUE_KINDS[form_kind].to_string())
            .or_insert(0);
        // The worsening must stay consistent, or scoring now
        // (rightly) rejects it instead of measuring
        // monotonicity: give the base the headroom the delta
        // needs, in the totals both sides then share. Cells:
        // matching must cover the delta so matching +
        // mismatches still equals the total. Rules: the
        // total must cover contentful + violations + delta.
        // Form needs none: map and count grow together.
        match component {
            0 if base.content_cells_matching < delta => {
                let short = delta - base.content_cells_matching;
                base.cells_total += short;
                base.content_cells_matching += short;
            }
            1 => {
                let needed = base.contentful_rules_satisfied
                    + base.rule_violations.values().sum::<usize>()
                    + delta;
                base.rules_total = base.rules_total.max(needed);
            }
            _ => {}
        }
        prop_assert!(base.validate().is_ok());
        let mut worse = base.clone();
        match component {
            0 => {
                worse.cell_mismatches += delta;
                worse.content_cells_matching =
                    worse.content_cells_matching.saturating_sub(delta);
            }
            1 => {
                *worse
                    .rule_violations
                    .get_mut(RULE_KINDS[rule_kind])
                    .expect("pre-inserted") += delta;
            }
            2 => {
                *worse
                    .form_violations
                    .get_mut(FORM_ISSUE_KINDS[form_kind])
                    .expect("pre-inserted") += delta;
                worse.form_issue_count += delta;
            }
            _ => worse.semantic_correct = Some(false),
        }
        prop_assert!(worse.validate().is_ok());
        let base_verdict = if base.exact_ideal() { 1.0 } else { 0.0 };
        let worse_verdict = if worse.exact_ideal() { 1.0 } else { 0.0 };
        // Worsening can destroy exactness, never create it.
        prop_assert!(!worse.exact_ideal() || base.exact_ideal());
        let base_scored = score_violations(base_verdict, &base, &profile).unwrap();
        let worse_scored = score_violations(worse_verdict, &worse, &profile).unwrap();
        prop_assert_eq!(base_scored.verdict, base_verdict);
        prop_assert_eq!(worse_scored.verdict, worse_verdict);
        prop_assert!(
            worse_scored.penalty >= base_scored.penalty,
            "penalty fell {} -> {} (component {component})",
            base_scored.penalty,
            worse_scored.penalty
        );
        // Strictness where the worsened component carries a
        // meaningful weight: `>=` alone passes a penalty that
        // ignores the component entirely (measured: only
        // 1124/2000 worsenings strictly raised the penalty,
        // the rest zero-weight/no-op cases). The increment
        // mirrors score_violations' rate formula; the guard
        // keeps float saturation (huge weights) out.
        let rate = |total: usize| -> f64 {
            if profile.normalize {
                if total == 0 {
                    0.0
                } else {
                    delta as f64 / total as f64
                }
            } else {
                delta as f64
            }
        };
        let increment = match component {
            0 => profile.cell_weight * rate(base.cells_total),
            1 => {
                profile
                    .rule_kind_weights
                    .get(RULE_KINDS[rule_kind])
                    .copied()
                    .unwrap_or(profile.rule_weight)
                    * rate(base.rules_total)
            }
            2 => {
                if profile.count_form {
                    profile
                        .form_kind_weights
                        .get(FORM_ISSUE_KINDS[form_kind])
                        .copied()
                        .unwrap_or(profile.form_weight)
                        * rate(base.form_denominator)
                } else {
                    0.0
                }
            }
            _ => profile.semantic_weight,
        };
        if increment > 1e-9 * (1.0 + base_scored.penalty) {
            prop_assert!(
                worse_scored.penalty > base_scored.penalty,
                "penalty flat {} -> {} despite increment {increment} (component {component})",
                base_scored.penalty,
                worse_scored.penalty
            );
        }
        prop_assert!(
            worse_scored.relative_score <= base_scored.relative_score,
            "relative rose {} -> {} (component {component})",
            base_scored.relative_score,
            worse_scored.relative_score
        );
        prop_assert!(
            worse_scored.closeness_key <= base_scored.closeness_key,
            "closeness improved {:?} -> {:?} (component {component})",
            base_scored.closeness_key,
            worse_scored.closeness_key
        );
    }
}

// ---------------------------------------------------------------------------
// 3. exact_ideal characterisation
// ---------------------------------------------------------------------------

proptest! {
    #![proptest_config(ProptestConfig::with_cases(4096))]

    /// `exact_ideal` is exactly: internally consistent counts
    /// (`validate` passes -- totals, matching/contentful
    /// counts, the per-kind form map agreeing with
    /// `form_issue_count`, known kinds, denominator >= 1),
    /// no cell mismatch, every rule kind at zero, no form
    /// issue in count or map, and not semantically wrong.
    /// Contradictory counts are never exact and never score;
    /// consistent counts score with 1.0 iff exact.
    #[test]
    fn prop_exact_ideal_characterisation(
        violations in raw_violations(),
        profile in valid_profile(),
    ) {
        let consistent = violations.validate().is_ok();
        let expected = consistent
            && violations.cell_mismatches == 0
            && violations.rule_violations.values().all(|&n| n == 0)
            && violations.form_issue_count == 0
            && violations.form_violations.values().all(|&n| n == 0)
            && violations.semantic_correct != Some(false);
        prop_assert_eq!(violations.exact_ideal(), expected);
        if consistent {
            let scored = score_violations(0.0, &violations, &profile).unwrap();
            prop_assert_eq!(scored.exact_ideal, expected);
            prop_assert_eq!(scored.relative_score == 1.0, expected);
        } else {
            prop_assert!(!violations.exact_ideal());
            let err = score_violations(1.0, &violations, &profile)
                .expect_err("contradictory counts must not score, even at verdict 1");
            prop_assert!(err.contains("inconsistent violations"), "{err}");
        }
    }
}

/// Deterministic pins for the characterisation's edges.
/// Since 2026-12-20 the old form-map asymmetry is a
/// contradiction, not a contract: `exact_ideal` reads the
/// count AND the map, and `validate` requires them to agree
/// (they do for every verifier-produced `Violations`).
/// Hand-built contradictory counts -- stray form map behind
/// a zero count included -- are never exact, are rejected
/// loudly at scoring, and never take the full grade.
#[test]
fn exact_ideal_edge_cases() {
    let ideal = Violations {
        cell_mismatches: 0,
        cells_total: 6,
        content_cells_matching: 6,
        rule_violations: BTreeMap::new(),
        rules_total: 2,
        contentful_rules_satisfied: 2,
        form_violations: BTreeMap::new(),
        form_issue_count: 0,
        form_denominator: 2,
        semantic_correct: None,
    };
    assert!(ideal.validate().is_ok());
    assert!(ideal.exact_ideal());

    // Zero-valued rule/form entries and a correct semantic
    // answer do not break exactness. Vacuous totals (zero
    // cells) are NOT exact (audit 2026-12-20, superseding
    // the earlier consistency-only pin): all-zero counts
    // over a zero-cell task took the full relative grade
    // for describing nothing. A real ideal has cells.
    let mut v = ideal.clone();
    v.rule_violations.insert("symmetry".to_string(), 0);
    v.form_violations.insert("other".to_string(), 0);
    v.semantic_correct = Some(true);
    assert!(v.validate().is_ok());
    assert!(v.exact_ideal());
    v.cells_total = 0;
    v.content_cells_matching = 0;
    v.rules_total = 0;
    v.contentful_rules_satisfied = 0;
    assert!(v.validate().is_ok());
    assert!(!v.exact_ideal());

    // Each component alone breaks exactness while staying
    // consistent (so it still scores, below the full grade):
    // the flaw itself, not a contradiction, is what fails it.
    let profile = ScoringProfile::from_json(r#"{"form_weight":1}"#).unwrap();
    let mut v = ideal.clone();
    v.cell_mismatches = 1;
    v.content_cells_matching = 5;
    assert!(v.validate().is_ok() && !v.exact_ideal());
    assert!(score_violations(0.0, &v, &profile).unwrap().relative_score < 1.0);
    let mut v = ideal.clone();
    v.rule_violations.insert("count".to_string(), 1);
    v.contentful_rules_satisfied = 1;
    assert!(v.validate().is_ok() && !v.exact_ideal());
    let mut v = ideal.clone();
    v.form_violations.insert("other".to_string(), 1);
    v.form_issue_count = 1;
    assert!(v.validate().is_ok() && !v.exact_ideal());
    let scored = score_violations(0.0, &v, &profile).unwrap();
    assert!(scored.penalty > 0.0 && scored.relative_score < 1.0);
    let mut v = ideal.clone();
    v.semantic_correct = Some(false);
    assert!(v.validate().is_ok() && !v.exact_ideal());

    // Every contradiction shape: never exact, loud rejection
    // at scoring even at verdict 1.0, no score to be perfect
    // with. First case is the audit shape verbatim.
    let mut contradictory: Vec<(&str, Violations)> = Vec::new();
    let mut v = ideal.clone();
    v.form_violations.insert("other".to_string(), 3);
    contradictory.push(("stray form map, zero count", v));
    let mut v = ideal.clone();
    v.form_issue_count = 2;
    contradictory.push(("form count, empty map", v));
    let mut v = ideal.clone();
    v.content_cells_matching = 5;
    contradictory.push(("matching + mismatches != total", v));
    let mut v = ideal.clone();
    v.content_cells_matching = 7;
    contradictory.push(("matching above total", v));
    let mut v = ideal.clone();
    v.contentful_rules_satisfied = 3;
    contradictory.push(("contentful above rules_total", v));
    let mut v = ideal.clone();
    v.rule_violations.insert("count".to_string(), 1);
    contradictory.push(("contentful + violations above rules_total", v));
    let mut v = ideal.clone();
    v.rule_violations.insert("bogus_rule_kind".to_string(), 0);
    contradictory.push(("unknown rule kind, even at zero", v));
    let mut v = ideal.clone();
    v.form_violations.insert("bogus_form_kind".to_string(), 0);
    contradictory.push(("unknown form kind, even at zero", v));
    let mut v = ideal.clone();
    v.form_denominator = 0;
    contradictory.push(("zero form denominator", v));
    for (name, v) in &contradictory {
        assert!(!v.exact_ideal(), "{name}");
        let err = v.validate().unwrap_err();
        assert!(err.contains("inconsistent violations"), "{name}: {err}");
        let err = score_violations(1.0, v, &profile).unwrap_err();
        assert!(err.contains("inconsistent violations"), "{name}: {err}");
    }
}

// ---------------------------------------------------------------------------
// 4. Parser robustness: arbitrary strings never panic
// ---------------------------------------------------------------------------

proptest! {
    #![proptest_config(ProptestConfig::with_cases(4096))]

    /// `ScoringProfile::from_json` on arbitrary text returns
    /// `Ok`/`Err`, never panics; anything it accepts validates
    /// and round-trips through `to_json` unchanged.
    #[test]
    fn prop_from_json_arbitrary_no_panic(text in profile_json_text()) {
        if let Ok(profile) = ScoringProfile::from_json(&text) {
            prop_assert!(profile.validate().is_ok());
            let reparsed = ScoringProfile::from_json(&profile.to_json())
                .expect("serialised profile must reparse");
            prop_assert_eq!(reparsed, profile);
        }
    }

    /// `parse_answer_text` on arbitrary text (bounded task
    /// dimensions) never panics and always returns a drawing
    /// of exactly the requested shape whose blocks sit in
    /// bounds, use task colours, and use alphabet symbols
    /// (or valid tokens when unrestricted).
    #[test]
    fn prop_parse_answer_text_arbitrary_no_panic(
        text in answer_text(),
        width in 1usize..=24,
        height in 1usize..=24,
        alphabet_mode in 0u8..4,
        color_mode in 0u8..4,
    ) {
        let alphabet: Option<Vec<String>> = match alphabet_mode {
            0 => None,
            1 => Some(vec!["*".to_string(), "#".to_string()]),
            2 => Some(Vec::new()),
            // Degenerate alphabet: empty/forbidden tokens must
            // be form issues, never panics.
            _ => Some(vec![
                "*".to_string(),
                "long".to_string(),
                "é".to_string(),
                "=".to_string(),
                "a b".to_string(),
                String::new(),
            ]),
        };
        let colors: Vec<String> = match color_mode {
            0 => vec!["red".to_string(), "blue".to_string()],
            1 => Vec::new(),
            2 => ["red", "blue", "green", "black", "white"]
                .iter()
                .map(|s| s.to_string())
                .collect(),
            // Degenerate colours, likewise.
            _ => vec![
                "red".to_string(),
                "red".to_string(),
                "weird".to_string(),
                "a b".to_string(),
                String::new(),
            ],
        };
        let (drawing, _issues) = parse_answer_text(
            &text,
            width,
            height,
            alphabet.as_deref(),
            &colors,
        );
        prop_assert_eq!(drawing.width, width);
        prop_assert_eq!(drawing.height, height);
        prop_assert_eq!(drawing.cells.len(), height);
        for (y, row) in drawing.cells.iter().enumerate() {
            prop_assert_eq!(row.len(), width);
            for (x, cell) in row.iter().enumerate() {
                if let Some(block) = cell {
                    prop_assert_eq!((block.x, block.y), (x, y));
                    prop_assert!(colors.contains(&block.color));
                    match &alphabet {
                        Some(symbols) => prop_assert!(symbols.contains(&block.symbol)),
                        None => prop_assert!(is_valid_token(&block.symbol)),
                    }
                }
            }
        }
    }

    /// Same robustness contract for the symbol-format parser
    /// (not required, same parser family, cheap to pin).
    #[test]
    fn prop_parse_symbol_answer_arbitrary_no_panic(
        text in answer_text(),
        width in 1usize..=24,
        height in 1usize..=24,
        symbols_mode in 0u8..3,
    ) {
        let colors: Vec<String> = ["red", "blue", "green", "black", "white"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        // Mode 2 is a degenerate alphabet (forbidden tokens).
        let symbols: Vec<String> = match symbols_mode {
            1 => vec!["*".to_string(), "#".to_string()],
            2 => vec!["=".to_string(), " ".to_string(), "*".to_string()],
            _ => Vec::new(),
        };
        let restricted = symbols_mode != 0;
        let (drawing, _issues) = parse_symbol_answer(
            &text,
            width,
            height,
            &colors,
            if restricted { Some(&symbols) } else { None },
        );
        prop_assert_eq!(drawing.width, width);
        prop_assert_eq!(drawing.height, height);
        prop_assert_eq!(drawing.cells.len(), height);
        for (y, row) in drawing.cells.iter().enumerate() {
            prop_assert_eq!(row.len(), width);
            for (x, cell) in row.iter().enumerate() {
                if let Some(block) = cell {
                    prop_assert_eq!((block.x, block.y), (x, y));
                    prop_assert!(colors.contains(&block.color));
                    if restricted {
                        prop_assert!(symbols.contains(&block.symbol));
                    }
                }
            }
        }
    }
}

/// Regression: deeply nested profile JSON used to overflow
/// the stack (SIGABRT, not a catchable panic) through the
/// recursive parser -- 100k opening brackets crashed the
/// process before the depth cap. It must now be a plain
/// `Err`, at any depth, for arrays and objects alike, while
/// legitimately nested profiles still parse.
#[test]
fn from_json_deep_nesting_is_error_not_crash() {
    for text in [
        "[".repeat(100_000),
        "{".repeat(100_000),
        "{\"a\":".repeat(50_000),
        "[".repeat(100_000) + &"]".repeat(100_000),
    ] {
        assert!(ScoringProfile::from_json(&text).is_err());
    }
    // A valid profile nests only a few levels; still accepted.
    assert!(ScoringProfile::from_json(
        r#"{"rule_kind_weights":{"symmetry":2},"form_kind_weights":{"other":1}}"#
    )
    .is_ok());
}

/// Regression: degenerate task vocabularies used to panic
/// the answer parsers through `Block::new` (empty colour in
/// the colour list matched by `=rr`; forbidden symbol in the
/// alphabet). They are form issues now.
#[test]
fn parse_answer_degenerate_vocabulary_is_issue_not_panic() {
    let (drawing, issues) = parse_answer_text("=rr", 1, 1, None, &[String::new()]);
    assert!(drawing.cells[0][0].is_none());
    assert!(!issues.is_empty());
    let alphabet = vec!["=".to_string(), String::new()];
    let (drawing, issues) =
        parse_answer_text("red==,red=", 2, 1, Some(&alphabet), &["red".to_string()]);
    assert!(drawing.cells[0].iter().all(|c| c.is_none()));
    assert!(!issues.is_empty());
    let symbols = vec!["=".to_string()];
    let (drawing, issues) = parse_symbol_answer("R=", 1, 1, &["red".to_string()], Some(&symbols));
    assert!(drawing.cells[0][0].is_none());
    assert!(!issues.is_empty());
}

// ---------------------------------------------------------------------------
// 5. Closeness key: verdict-first dominance
// ---------------------------------------------------------------------------

proptest! {
    #![proptest_config(ProptestConfig::with_cases(2048))]

    /// A verdict-1 reply outranks every verdict-0 reply in
    /// closeness, whatever the (consistent) violation counts
    /// and whatever (valid) profiles produced the keys: the
    /// verdict is the first key component and no later
    /// component can outweigh it. Keys at real verdicts are
    /// always comparable (no NaN can enter). Coherent counts
    /// on purpose: contradictory counts get no key at all
    /// (rejected above), and raw draws would starve this
    /// dominance branch to near-vacuity.
    #[test]
    fn prop_closeness_verdict_first_dominance(
        winner in coherent_violations(),
        loser in coherent_violations(),
        winner_profile in valid_profile(),
        loser_profile in valid_profile(),
    ) {
        prop_assert!(winner.validate().is_ok() && loser.validate().is_ok());
        let winner_scored = score_violations(1.0, &winner, &winner_profile).unwrap();
        let loser_scored = score_violations(0.0, &loser, &loser_profile).unwrap();
        prop_assert!(
            winner_scored.closeness_key > loser_scored.closeness_key,
            "verdict-1 key {:?} must dominate verdict-0 key {:?}",
            winner_scored.closeness_key,
            loser_scored.closeness_key
        );
        prop_assert_eq!(
            winner_scored
                .closeness_key
                .partial_cmp(&loser_scored.closeness_key),
            Some(std::cmp::Ordering::Greater)
        );
    }

    /// Profile JSON round-trip: every valid profile survives
    /// `to_json` -> `from_json` unchanged (including zero,
    /// huge and subnormal-tiny weights).
    #[test]
    fn prop_profile_json_roundtrip(profile in valid_profile()) {
        prop_assert!(profile.validate().is_ok());
        let reparsed = ScoringProfile::from_json(&profile.to_json())
            .expect("serialised valid profile must reparse");
        prop_assert_eq!(reparsed, profile);
    }
}

/// Deterministic strategy-coverage floors (2026-12-20 audit).
/// Property tests cannot assert their own branch coverage;
/// this samples each strategy with a fixed-seed runner and
/// asserts the branches the properties rely on actually
/// occur. Floors are set well below measured values; a
/// strategy edit that starves a branch fails here instead of
/// silently vacating a property.
#[test]
fn strategy_coverage_counts() {
    use proptest::strategy::ValueTree;
    use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};

    fn sample<T>(strategy: impl Strategy<Value = T>, n: usize) -> Vec<T> {
        let mut runner = TestRunner::new_with_rng(
            Config::default(),
            TestRng::deterministic_rng(RngAlgorithm::ChaCha),
        );
        (0..n)
            .map(|_| strategy.new_tree(&mut runner).unwrap().current())
            .collect()
    }

    // Profile JSON: accepted branch (was 4/4000 before the
    // near-valid templates).
    let texts = sample(profile_json_text(), 2000);
    let accepted = texts
        .iter()
        .filter(|text| ScoringProfile::from_json(text).is_ok())
        .count();
    println!("coverage from_json accepted={accepted}/2000");
    assert!(
        accepted >= 100,
        "from_json Ok branch starved: {accepted}/2000"
    );

    // Coherent violations: exact ideal and form-only flaw.
    let coherent = sample(coherent_violations(), 2000);
    let exact = coherent.iter().filter(|v| v.exact_ideal()).count();
    let form_only = coherent
        .iter()
        .filter(|v| {
            v.cell_mismatches == 0
                && v.rule_violations.values().all(|&n| n == 0)
                && v.form_issue_count > 0
        })
        .count();
    println!("coverage coherent exact={exact}/2000 form_only={form_only}/2000");
    assert!(exact >= 100, "coherent exact starved: {exact}/2000");
    assert!(
        form_only >= 100,
        "coherent form-only starved: {form_only}/2000"
    );
    // Coherent means consistent, all of them: a generator
    // drift back into contradictory counts (zero form
    // denominator, rule sum over total) fails here even if
    // exact/form-only floors still pass.
    let coherent_consistent = coherent.iter().filter(|v| v.validate().is_ok()).count();
    println!("coverage coherent consistent={coherent_consistent}/2000");
    assert_eq!(coherent_consistent, 2000);

    // Raw violations: unknown keys and form-map disagreement
    // are the point of the raw strategy; both must occur, and
    // known keys must also occur (unknown measured 84%).
    let raw = sample(raw_violations(), 2000);
    let unknown = raw
        .iter()
        .filter(|v| v.rule_violations.contains_key("bogus_rule_kind"))
        .count();
    let known = raw
        .iter()
        .filter(|v| v.rule_violations.keys().any(|k| k != "bogus_rule_kind"))
        .count();
    let disagree = raw
        .iter()
        .filter(|v| v.form_violations.values().sum::<usize>() != v.form_issue_count)
        .count();
    println!("coverage raw unknown={unknown}/2000 known={known}/2000 disagree={disagree}/2000");
    assert!(unknown >= 500, "raw unknown keys starved: {unknown}/2000");
    assert!(known >= 500, "raw known keys starved: {known}/2000");
    assert!(
        disagree >= 1000,
        "raw form disagreement starved: {disagree}/2000"
    );
    // The rejection branch must be the dense one, and the
    // audit shape (exactness-read fields zero, counts still
    // contradictory) must actually occur and never be exact:
    // otherwise the loud-rejection properties are vacuous.
    let contradictory = raw.iter().filter(|v| v.validate().is_err()).count();
    let audit_shape: Vec<&Violations> = raw
        .iter()
        .filter(|v| {
            v.cell_mismatches == 0
                && v.rule_violations.values().all(|&n| n == 0)
                && v.form_issue_count == 0
                && v.semantic_correct != Some(false)
                && v.validate().is_err()
        })
        .collect();
    println!(
        "coverage raw contradictory={contradictory}/2000 audit_shape={}/2000",
        audit_shape.len()
    );
    assert!(
        contradictory >= 1500,
        "raw contradictory branch starved: {contradictory}/2000"
    );
    assert!(
        audit_shape.len() >= 50,
        "audit shape starved: {}/2000",
        audit_shape.len()
    );
    assert!(audit_shape.iter().all(|v| !v.exact_ideal()));

    // Answer text at a fixed 4x4 shape: blocks and clean
    // parses in both formats (word soup alone: 0 blocks).
    let answers = sample(answer_text(), 1000);
    let colours: Vec<String> = vec!["red".into(), "blue".into()];
    let alphabet: Vec<String> = vec!["*".into(), "#".into()];
    let (mut word_clean, mut word_blocks, mut symbol_clean, mut symbol_blocks) =
        (0usize, 0usize, 0usize, 0usize);
    for text in &answers {
        let (drawing, issues) = parse_answer_text(text, 4, 4, Some(&alphabet), &colours);
        word_clean += issues.is_empty() as usize;
        word_blocks += drawing.cells.iter().flatten().flatten().count();
        let (drawing, issues) = parse_symbol_answer(text, 4, 4, &colours, Some(&alphabet));
        symbol_clean += issues.is_empty() as usize;
        symbol_blocks += drawing.cells.iter().flatten().flatten().count();
    }
    println!(
        "coverage answers word_clean={word_clean}/1000 word_blocks={word_blocks} symbol_clean={symbol_clean}/1000 symbol_blocks={symbol_blocks}"
    );
    assert!(word_blocks >= 500, "word blocks starved: {word_blocks}");
    assert!(
        symbol_blocks >= 500,
        "symbol blocks starved: {symbol_blocks}"
    );
    assert!(word_clean >= 10, "word clean parses starved");
    assert!(symbol_clean >= 10, "symbol clean parses starved");

    // Profiles: zero, huge and ordinary weights all occur.
    let profiles = sample(valid_profile(), 1000);
    let zero = profiles.iter().filter(|p| p.cell_weight == 0.0).count();
    let huge = profiles.iter().filter(|p| p.cell_weight >= 1e12).count();
    let rule_first = profiles
        .iter()
        .filter(|p| p.ordering == Ordering::RuleFirst)
        .count();
    println!("coverage profiles zero={zero}/1000 huge={huge}/1000 rule_first={rule_first}/1000");
    assert!(zero >= 100, "zero weights starved: {zero}/1000");
    assert!(huge >= 10, "huge weights starved: {huge}/1000");
    assert!(
        (300..=700).contains(&rule_first),
        "ordering skewed: {rule_first}/1000"
    );
}
