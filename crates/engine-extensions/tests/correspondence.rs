//! Rust↔Lean correspondence strengthening (2026-12-18).
//!
//! These integration tests exercise only the public API and
//! mirror, on the Rust side, the verdict-shape theorems proven
//! in `lean/GeneralTrainingNecessity.lean` §7 and
//! `lean/RelationalRules.lean`: the ideal passes with verdict
//! exactly 1, any mutation fails with verdict exactly 0,
//! generation is deterministic per seed, nested layers conjoin,
//! and attack plans never enter the headline. The Lean file
//! proves the abstract shape for all rule lists; these tests
//! check the compiled Rust behaviour on a seed/level grid.
//! Neither alone proves the binary; together with the
//! equivalence batteries they bound the correspondence.

use engine_extensions::extension::{ExtensionParams, TaskExtension};
use engine_extensions::nested::{attack_plan, AttackCriterion, NestedAttack};
use engine_extensions::relational::{break_allocation, break_report, RelationalRules};
use std::collections::HashSet;

fn params(pairs: &[(&str, &str)]) -> ExtensionParams {
    pairs
        .iter()
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect()
}

fn mutated(ideal: &str) -> String {
    // A mutation guaranteed different from the ideal text.
    // NOTE: this is a FORM-only mutation -- measured
    // 2026-12-20, its content_score stays 1.0 on the whole
    // grid, so verdict 0 here proves form sensitivity only.
    // Content sensitivity needs the mutations below.
    format!("{ideal}\n#mutation")
}

/// Flip the first alphanumeric character: a content mutation
/// inside the board, same shape.
fn flipped(ideal: &str) -> String {
    let mut chars: Vec<char> = ideal.chars().collect();
    if let Some(c) = chars.iter_mut().find(|c| c.is_alphanumeric()) {
        *c = if *c == 'Z' { 'Y' } else { 'Z' };
    }
    chars.into_iter().collect()
}

/// Reverse the lines: same encoding shape, wrong content
/// (measured form_score 1.0, content < 1.0, verdict 0 on all
/// 24 grid tasks).
fn reversed_lines(ideal: &str) -> String {
    ideal.lines().rev().collect::<Vec<_>>().join("\n")
}

#[test]
fn relational_ideal_passes_mutation_fails_across_grid() {
    for level in [0usize, 4, 8, 12, 16, 20] {
        for seed in [1u64, 7, 42, 1000] {
            let p = params(&[("level", &level.to_string())]);
            let task = RelationalRules.generate(seed, &p).unwrap();
            assert!(task.unique, "level {level} seed {seed}");
            let ideal = RelationalRules.score(&task, &task.ideal).unwrap();
            assert_eq!(ideal.verdict, 1.0, "level {level} seed {seed}");
            assert_eq!(ideal.content_score, 1.0, "level {level} seed {seed}");
            assert_eq!(ideal.form_score, 1.0, "level {level} seed {seed}");
            assert_eq!(ideal.classification, "exact", "level {level} seed {seed}");
            // Form-only mutation: verdict 0, content perfect,
            // form imperfect (content/form separation).
            let bad = RelationalRules.score(&task, &mutated(&task.ideal)).unwrap();
            assert_eq!(bad.verdict, 0.0, "level {level} seed {seed}");
            assert_eq!(bad.content_score, 1.0, "level {level} seed {seed}");
            assert!(bad.form_score < 1.0, "level {level} seed {seed}");
            // Content mutations: a scorer blind to content
            // (form-only) would pass these; it must not.
            let empty = RelationalRules.score(&task, "").unwrap();
            assert_eq!(empty.verdict, 0.0, "level {level} seed {seed}");
            assert_eq!(empty.content_score, 0.0, "level {level} seed {seed}");
            let flip = flipped(&task.ideal);
            assert_ne!(flip, task.ideal, "level {level} seed {seed}");
            assert_eq!(
                RelationalRules.score(&task, &flip).unwrap().verdict,
                0.0,
                "flip level {level} seed {seed}"
            );
            let rev = reversed_lines(&task.ideal);
            assert_ne!(rev, task.ideal, "level {level} seed {seed}");
            let rev_score = RelationalRules.score(&task, &rev).unwrap();
            assert_eq!(rev_score.verdict, 0.0, "rev level {level} seed {seed}");
            assert!(
                rev_score.content_score < 1.0,
                "rev content level {level} seed {seed}"
            );
            // Deterministic regeneration: same seed, same task,
            // every field -- not just prompt/ideal.
            let again = RelationalRules.generate(seed, &p).unwrap();
            assert_eq!(task.prompt, again.prompt);
            assert_eq!(task.ideal, again.ideal);
            assert_eq!(task.metadata, again.metadata);
            assert_eq!(task.params, again.params);
            assert_eq!(task.unique, again.unique);
            assert_eq!(task.extension, again.extension);
            // The ideal never leaks into the prompt -- neither
            // whole nor line by line (a partial leak of most
            // lines passed the whole-text check before).
            assert!(
                !task.prompt.contains(task.ideal.trim()),
                "ideal leaked at level {level} seed {seed}"
            );
            for line in task.ideal.lines() {
                if line.len() >= 8 {
                    assert!(
                        !task.prompt.contains(line),
                        "ideal line leaked at level {level} seed {seed}: {line:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn relational_prompts_distinct_across_seeds() {
    let p = params(&[("level", "8")]);
    let prompts: HashSet<String> = (0..30u64)
        .map(|seed| RelationalRules.generate(seed, &p).unwrap().prompt)
        .collect();
    assert_eq!(prompts.len(), 30);
}

#[test]
fn nested_ideal_passes_mutation_fails_across_depths() {
    for depth in [1usize, 2, 3] {
        for seed in [3u64, 11, 99] {
            let p = params(&[("depth", &depth.to_string()), ("level", "6")]);
            let task = NestedAttack.generate(seed, &p).unwrap();
            assert!(task.unique, "depth {depth} seed {seed}");
            let ideal = NestedAttack.score(&task, &task.ideal).unwrap();
            assert_eq!(ideal.verdict, 1.0, "depth {depth} seed {seed}");
            assert_eq!(ideal.content_score, 1.0, "depth {depth} seed {seed}");
            assert_eq!(ideal.form_score, 1.0, "depth {depth} seed {seed}");
            assert_eq!(
                ideal.classification, "nested_exact",
                "depth {depth} seed {seed}"
            );
            let bad = NestedAttack.score(&task, &mutated(&task.ideal)).unwrap();
            assert_eq!(bad.verdict, 0.0, "depth {depth} seed {seed}");
            // Content mutations, as in the relational grid.
            let empty = NestedAttack.score(&task, "").unwrap();
            assert_eq!(empty.verdict, 0.0, "depth {depth} seed {seed}");
            assert_eq!(empty.content_score, 0.0, "depth {depth} seed {seed}");
            let flip = flipped(&task.ideal);
            assert_ne!(flip, task.ideal, "depth {depth} seed {seed}");
            assert_eq!(
                NestedAttack.score(&task, &flip).unwrap().verdict,
                0.0,
                "flip depth {depth} seed {seed}"
            );
            let again = NestedAttack.generate(seed, &p).unwrap();
            assert_eq!(task.prompt, again.prompt);
            assert_eq!(task.ideal, again.ideal);
            assert_eq!(task.metadata, again.metadata);
        }
    }
}

#[test]
fn attack_plans_never_enter_headline() {
    // Beyond headline: attempts/failures/status accounting and
    // the criterion echo were previously unasserted -- a plan
    // that miscounted failures or never escalated passed.
    for criterion in AttackCriterion::ALL {
        for outcomes in ["", "1", "111", "0", "110"] {
            let plan = attack_plan(criterion, 50, &params(&[("level", "6")]), outcomes).unwrap();
            assert!(!plan.headline, "{} {outcomes}", criterion.name());
            assert_eq!(plan.criterion, criterion, "{} {outcomes}", criterion.name());
            assert_eq!(
                plan.attempts,
                outcomes.len(),
                "{} {outcomes}",
                criterion.name()
            );
            assert_eq!(
                plan.failures,
                outcomes.matches('0').count(),
                "{} {outcomes}",
                criterion.name()
            );
            let expected_status = if plan.failures > 0 {
                "flaw_found"
            } else {
                "continue"
            };
            assert_eq!(
                plan.status,
                expected_status,
                "{} {outcomes}",
                criterion.name()
            );
            assert!(
                plan.next_params
                    .iter()
                    .any(|(k, v)| k == "criterion" && v == criterion.name()),
                "{} {outcomes}: next_params {:?}",
                criterion.name(),
                plan.next_params
            );
        }
        // Budget exhausted with all passes is its own status,
        // distinct from both continue and flaw_found; a flaw
        // exactly at the budget is still flaw_found.
        let plan = attack_plan(criterion, 3, &params(&[("level", "6")]), "111").unwrap();
        assert_eq!(
            plan.status,
            "budget_exhausted_all_pass",
            "{}",
            criterion.name()
        );
        assert!(!plan.headline);
        let plan = attack_plan(criterion, 3, &params(&[("level", "6")]), "110").unwrap();
        assert_eq!(plan.status, "flaw_found", "{}", criterion.name());
    }
    // Escalation actually moves the criterion's own axis:
    // difficulty-escalation raises level per pass, nested-depth
    // raises depth, seed-search holds level (its axis is seeds).
    let level_of = |plan: &engine_extensions::nested::AttackPlan| -> usize {
        plan.next_params
            .iter()
            .find(|(k, _)| k == "level")
            .unwrap()
            .1
            .parse()
            .unwrap()
    };
    let esc = |outcomes: &str| {
        attack_plan(
            AttackCriterion::ALL
                .into_iter()
                .find(|c| c.name() == "difficulty-escalation")
                .unwrap(),
            50,
            &params(&[("level", "6")]),
            outcomes,
        )
        .unwrap()
    };
    assert_eq!(level_of(&esc("")), 6);
    assert_eq!(level_of(&esc("1")), 7);
    assert_eq!(level_of(&esc("111")), 9);
}

#[test]
fn break_report_threshold_semantics() {
    // Passes below 8, all fail at >= 8: breaking level 8.
    let results: Vec<(usize, bool)> = (0..=12).map(|level| (level, level < 8)).collect();
    let report = break_report(&results);
    assert_eq!(report.breaking_level, Some(8));
    assert_eq!(report.status, "broken");
    assert!(report.score_interval.0 < report.score_interval.1);
    // All pass: not broken within range.
    let report = break_report(&[(0, true), (5, true), (10, true)]);
    assert_eq!(report.breaking_level, None);
    assert_eq!(report.status, "not_broken_within_range");
    // All fail from the floor.
    let report = break_report(&[(2, false), (3, false)]);
    assert_eq!(report.breaking_level, Some(2));
    assert_eq!(report.status, "breaks_at_floor");
    // Attempted/passes accounting (previously unasserted).
    let report = break_report(&results);
    assert_eq!(report.attempted, 13);
    assert_eq!(report.passes, 8);
    assert!((0.0..=100.0).contains(&report.score_interval.0));
    assert!((0.0..=100.0).contains(&report.score_interval.1));
    // Allocation covers exactly the requested count in range
    // AND actually spreads: every level in [0, 20] appears
    // (a constant allocation passed the old assertions).
    let alloc = break_allocation(50, 0, 20);
    assert_eq!(alloc.len(), 50);
    assert!(alloc.iter().all(|level| *level <= 20));
    let distinct: HashSet<usize> = alloc.iter().copied().collect();
    assert_eq!(distinct.len(), 21, "allocation must cover all levels");
    // Degenerate allocations are empty/singleton, never panic.
    assert!(break_allocation(0, 0, 20).is_empty());
    assert!(break_allocation(5, 10, 3).is_empty());
    assert_eq!(break_allocation(7, 4, 4), vec![4; 7]);
    assert_eq!(break_allocation(1, 0, 20).len(), 1);
}

#[test]
fn no_artificial_caps_on_interlocking() {
    // Beyond every old cap: level 40 (was 20), size 24 (was
    // 15), symbols 40 (was 18), rules 300 (was 80), depth 12
    // (was 6). Only feasibility/safety bounds remain, loudly.
    let p = params(&[
        ("level", "40"),
        ("size", "24"),
        ("symbols", "40"),
        ("rules", "300"),
    ]);
    let task = RelationalRules.generate(5, &p).unwrap();
    assert!(task.unique);
    assert_eq!(
        RelationalRules.score(&task, &task.ideal).unwrap().verdict,
        1.0
    );
    let rules: usize = task.meta("rules").unwrap().parse().unwrap();
    assert!(rules >= 300, "rules {rules}");
    let nested = NestedAttack
        .generate(5, &params(&[("depth", "12"), ("level", "30")]))
        .unwrap();
    assert_eq!(
        NestedAttack.score(&nested, &nested.ideal).unwrap().verdict,
        1.0
    );
    // Mathematical infeasibility still fails loudly, never
    // silently duplicates rules.
    assert!(RelationalRules
        .generate(
            5,
            &params(&[("size", "4"), ("symbols", "3"), ("rules", "100000")])
        )
        .is_err());
}
