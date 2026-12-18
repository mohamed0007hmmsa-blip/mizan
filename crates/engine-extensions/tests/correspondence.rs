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
    format!("{ideal}\n#mutation")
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
            let bad = RelationalRules.score(&task, &mutated(&task.ideal)).unwrap();
            assert_eq!(bad.verdict, 0.0, "level {level} seed {seed}");
            // Deterministic regeneration: same seed, same task.
            let again = RelationalRules.generate(seed, &p).unwrap();
            assert_eq!(task.prompt, again.prompt);
            assert_eq!(task.ideal, again.ideal);
            // The ideal never leaks into the prompt.
            assert!(
                !task.prompt.contains(task.ideal.trim()),
                "ideal leaked at level {level} seed {seed}"
            );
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
            let bad = NestedAttack.score(&task, &mutated(&task.ideal)).unwrap();
            assert_eq!(bad.verdict, 0.0, "depth {depth} seed {seed}");
        }
    }
}

#[test]
fn attack_plans_never_enter_headline() {
    for criterion in AttackCriterion::ALL {
        for outcomes in ["", "1", "111", "0", "110"] {
            let plan = attack_plan(criterion, 50, &params(&[("level", "6")]), outcomes).unwrap();
            assert!(!plan.headline, "{} {outcomes}", criterion.name());
        }
    }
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
    // Allocation covers exactly the requested count in range.
    let alloc = break_allocation(50, 0, 20);
    assert_eq!(alloc.len(), 50);
    assert!(alloc.iter().all(|level| *level <= 20));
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
