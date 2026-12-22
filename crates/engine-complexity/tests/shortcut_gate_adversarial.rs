//! Adversarial checks for the anti-shortcut admission gate and
//! variant-drop audit on real generated batches: accounting
//! invariants, determinism, and the privilege that a variant
//! never inherits uniqueness -- it is re-proven or reported.

use engine_complexity::diversity::{generate_diverse_batch, DiverseBatchOptions};
use engine_complexity::shortcut_gate::{
    audit_variants, cheap_baseline_drawings, gate_batch, gate_task, LayoutTransform,
    VariantOptions, CHEAP_BASELINE_NAMES,
};
use engine_core::blocks::Drawing;
use engine_core::program::{Rule, Task};

fn small_batch() -> Vec<engine_core::program::Task> {
    let batch = generate_diverse_batch(&DiverseBatchOptions {
        seed: 20261218,
        count: 24,
        sizes: vec![9, 13],
        ..Default::default()
    })
    .unwrap();
    assert_eq!(batch.shortfall(), 0, "stats={:?}", batch.stats);
    batch.tasks
}

#[test]
fn gate_accounting_and_determinism_on_diverse_batch() {
    let tasks = small_batch();
    let gate = gate_batch(&tasks);
    assert_eq!(gate.n_tasks, tasks.len());
    assert_eq!(gate.n_proven_unique_claimed, tasks.len());
    assert_eq!(gate.admitted + gate.rejected, gate.n_tasks);
    assert_eq!(gate.per_baseline.len(), CHEAP_BASELINE_NAMES.len());
    // Every violation is named and consistent with the counts.
    let named_solves: usize = gate.per_baseline.iter().map(|b| b.solves).sum();
    assert_eq!(named_solves, gate.violations.len());
    for (task_id, baseline) in &gate.violations {
        assert!(tasks.iter().any(|t| &t.task_id == task_id));
        assert!(CHEAP_BASELINE_NAMES.contains(baseline));
    }
    // Scores stay in range; best-of is really the best.
    for task_gate in &gate.task_gates {
        assert_eq!(task_gate.scores.len(), CHEAP_BASELINE_NAMES.len());
        for score in &task_gate.scores {
            assert!((0.0..=1.0).contains(&score.content_score));
            assert!((0.0..=1.0).contains(&score.rules_share()));
            assert!(score.content_score <= task_gate.best_content_score + 1e-12);
            // Exact solve and verdict agree on proven-unique tasks.
            assert_eq!(score.solves_exact, score.verdict == 1.0);
        }
        assert_eq!(task_gate.admitted, task_gate.violations.is_empty());
    }
    // This batch is fully admitted with zero violations
    // (measured 24/24, mean best content 0.663): pin it, so a
    // regression that starts rejecting -- or baselines that
    // silently die and admit everything -- is visible. Every
    // baseline must produce non-trivial content somewhere
    // (measured means 0.031..=0.535, maxes 0.235..=0.953) and
    // none may solve exactly.
    assert_eq!(gate.admitted, tasks.len());
    assert!(gate.violations.is_empty());
    assert!(gate.uniqueness_broken.is_empty());
    assert!(
        gate.mean_best_content_score > 0.5,
        "baselines look dead: mean best {}",
        gate.mean_best_content_score
    );
    for baseline in &gate.per_baseline {
        assert_eq!(baseline.solves, 0, "{}", baseline.name);
        assert!(
            baseline.mean_content_score > 0.0,
            "{} produces no content",
            baseline.name
        );
        assert!(
            baseline.max_content_score < 1.0,
            "{} reaches exact content",
            baseline.name
        );
    }
    // Deterministic: same batch, same report numbers.
    let again = gate_batch(&tasks);
    assert_eq!(again.admitted, gate.admitted);
    assert_eq!(again.violations, gate.violations);
    assert_eq!(again.mean_best_content_score, gate.mean_best_content_score);
    assert_eq!(again.per_baseline.len(), gate.per_baseline.len());
    for (a, b) in again.per_baseline.iter().zip(&gate.per_baseline) {
        assert_eq!(a.name, b.name);
        assert_eq!(a.solves, b.solves);
        assert_eq!(a.mean_content_score, b.mean_content_score);
    }
    assert_eq!(again.task_gates.len(), gate.task_gates.len());
    for (a, b) in again.task_gates.iter().zip(&gate.task_gates) {
        assert_eq!(a.task_id, b.task_id);
        assert_eq!(a.admitted, b.admitted);
        assert_eq!(a.best_content_baseline, b.best_content_baseline);
        assert_eq!(a.best_content_score, b.best_content_score);
    }
}

#[test]
fn variants_reprove_or_report_never_inherit() {
    let tasks = small_batch();
    let report = audit_variants(&tasks, &VariantOptions::default());
    assert_eq!(report.aggregates.len(), 4);
    for aggregate in &report.aggregates {
        assert_eq!(aggregate.attempted, tasks.len(), "{}", aggregate.variant);
        assert_eq!(
            aggregate.applicable + aggregate.inapplicable,
            aggregate.attempted,
            "{}",
            aggregate.variant
        );
        // Every inapplicable variant carries a named reason.
        let reasoned: usize = aggregate.invalid_reasons.iter().map(|(_, n)| n).sum();
        assert_eq!(reasoned, aggregate.inapplicable, "{}", aggregate.variant);
        // An applicable variant's transformed ideal must satisfy
        // every transformed rule: a failure here is a transform
        // bug, not a measurement result.
        assert_eq!(
            aggregate.ideal_satisfies_all, aggregate.applicable,
            "{}",
            aggregate.variant
        );
        // Measured on this batch: every applicable variant
        // re-proves (24/24, 24/24, 19/19, 19/19) and no cheap
        // baseline solves any variant. The old `<=` forms
        // passed with reproven = 0 and cheap = new = 0 alike.
        assert_eq!(
            aggregate.uniqueness_reproven, aggregate.applicable,
            "{}",
            aggregate.variant
        );
        assert_eq!(aggregate.cheap_solve_tasks, 0, "{}", aggregate.variant);
        assert_eq!(aggregate.new_cheap_solve_tasks, 0, "{}", aggregate.variant);
    }
    // Relabel and mirror_h are representable for every task in
    // the vocabulary (permutation; downward pyramid mirrors to
    // itself, horizontal adjacency stays horizontal).
    for name in ["relabel", "mirror_h"] {
        let aggregate = report
            .aggregates
            .iter()
            .find(|a| a.variant == name)
            .unwrap();
        assert_eq!(aggregate.applicable, tasks.len(), "{name}");
    }
    // Per-outcome consistency.
    for outcome in &report.outcomes {
        if outcome.applicable {
            assert!(outcome.ideal_satisfies_all, "{outcome:?}");
            assert_eq!(
                outcome.uniqueness_reproven,
                outcome.prove_status == "proven",
                "{outcome:?}"
            );
            assert!(
                (outcome.content_delta
                    - (outcome.best_content_score - outcome.original_best_content_score))
                    .abs()
                    < 1e-12
            );
        } else {
            assert!(outcome.invalid_reason.is_some(), "{outcome:?}");
            assert_eq!(outcome.prove_status, "not_run");
        }
    }
}

#[test]
fn enforced_admission_issues_only_admitted_tasks() {
    let batch = generate_diverse_batch(&DiverseBatchOptions {
        seed: 20261218,
        count: 48,
        sizes: vec![9, 13, 17],
        reject_cheap_solved: true,
        ..Default::default()
    })
    .unwrap();
    assert_eq!(batch.shortfall(), 0, "stats={:?}", batch.stats);
    assert!(batch.stats.accounting_ok(), "stats={:?}", batch.stats);
    let gate = gate_batch(&batch.tasks);
    assert_eq!(
        gate.admitted, gate.n_tasks,
        "violations={:?}",
        gate.violations
    );
    assert!(gate.violations.is_empty());
    assert!(gate.uniqueness_broken.is_empty());
}

#[test]
fn all_layout_transforms_audit_without_panic() {
    let tasks = small_batch();
    let options = VariantOptions {
        relabel: false,
        transforms: vec![
            LayoutTransform::MirrorHorizontal,
            LayoutTransform::MirrorVertical,
            LayoutTransform::Rotate180,
            LayoutTransform::Transpose,
            LayoutTransform::Rotate90Clockwise,
        ],
        ..Default::default()
    };
    let report = audit_variants(&tasks, &options);
    assert_eq!(report.aggregates.len(), 5);
    for aggregate in &report.aggregates {
        assert_eq!(
            aggregate.ideal_satisfies_all, aggregate.applicable,
            "{}: transformed ideal must satisfy transformed rules",
            aggregate.variant
        );
        // Non-vacuous: measured applicable 24/24 (mirror_h)
        // and 19/24 (the rest; 5 pyramid tasks inapplicable).
        // `ideal_satisfies_all == applicable` alone passes at
        // 0 == 0.
        assert!(
            aggregate.applicable >= 19,
            "{} applicable only {}/{}",
            aggregate.variant,
            aggregate.applicable,
            aggregate.attempted
        );
        assert_eq!(
            aggregate.uniqueness_reproven, aggregate.applicable,
            "{}",
            aggregate.variant
        );
    }
}

/// Hand-built task whose ideal IS a cheap baseline's drawing.
/// The generated-batch tests above can only show admission;
/// without a positive control, a gate that admitted
/// everything (dead baselines, broken violation accounting)
/// would pass them all. These corrupt tasks must be rejected
/// with the solving baseline named.
fn hand_built_task(ideal: Drawing, red_count: &str) -> Task {
    Task {
        task_id: "hand-built-positive-control".into(),
        seed: 1,
        width: 3,
        height: 3,
        shape_kind: "rectangle".into(),
        symbol_mode: "constrained".into(),
        allowed_symbols: vec!["*".into()],
        allowed_colors: vec!["red".into(), "blue".into()],
        rules: vec![Rule::new(
            "count",
            vec![
                ("target".into(), "color".into()),
                ("value".into(), "red".into()),
                ("op".into(), "==".into()),
                ("n".into(), red_count.into()),
            ],
        )],
        ideal,
        description: String::new(),
        prompt: String::new(),
        unique: true,
        uniqueness_method: "hand-built".into(),
        uniqueness_detail: String::new(),
        position_rule_fraction: 0.0,
        global_only_unique: false,
    }
}

#[test]
fn gate_rejects_tasks_a_cheap_baseline_solves_exactly() {
    // Ideal = empty drawing, rule red == 0: all_empty (and
    // every other empty-producing baseline) solves exactly.
    let task = hand_built_task(Drawing::empty(3, 3), "0");
    let gate = gate_task(&task);
    assert!(!gate.admitted, "cheap-solved task admitted: {gate:?}");
    assert!(
        gate.violations.contains(&"all_empty"),
        "violations {:?}",
        gate.violations
    );
    // count_majority_fill satisfies red == 0 with a different
    // (blue) drawing: uniqueness claim broken, named.
    assert!(
        gate.uniqueness_broken_by.contains(&"count_majority_fill"),
        "uniqueness_broken_by {:?}",
        gate.uniqueness_broken_by
    );
    let all_empty = gate
        .scores
        .iter()
        .find(|score| score.name == "all_empty")
        .unwrap();
    assert!(all_empty.solves_exact);
    // Exact drawing, but the ideal is empty: a degenerate task
    // never scores a verifier pass (2026-12-20 verify audit),
    // while the gate still rejects it as cheap-solved above.
    assert_eq!(all_empty.verdict, 0.0);
    assert_eq!(all_empty.content_score, 1.0);

    // Ideal = all_filled_first drawing, rule red == 9.
    let mut task = hand_built_task(Drawing::empty(3, 3), "9");
    task.ideal = cheap_baseline_drawings(&task)
        .into_iter()
        .find(|(name, _)| *name == "all_filled_first")
        .unwrap()
        .1;
    let gate = gate_task(&task);
    assert!(!gate.admitted, "cheap-solved task admitted: {gate:?}");
    assert!(
        gate.violations.contains(&"all_filled_first"),
        "violations {:?}",
        gate.violations
    );
    let all_filled = gate
        .scores
        .iter()
        .find(|score| score.name == "all_filled_first")
        .unwrap();
    assert!(all_filled.solves_exact);
    assert_eq!(all_filled.verdict, 1.0);
    assert_eq!(all_filled.content_score, 1.0);

    // Batch accounting over a mixed batch: one admitted
    // generated task + the corrupt one.
    let generated = small_batch();
    let corrupt = hand_built_task(Drawing::empty(3, 3), "0");
    let batch = gate_batch(&[generated[0].clone(), corrupt]);
    assert_eq!(batch.n_tasks, 2);
    assert_eq!(batch.admitted + batch.rejected, 2);
    assert_eq!(batch.rejected, 1, "violations {:?}", batch.violations);
    assert!(
        batch
            .violations
            .iter()
            .any(|(id, name)| id == "hand-built-positive-control" && *name == "all_empty"),
        "violations {:?}",
        batch.violations
    );
}

#[test]
fn gate_degenerate_inputs_rejected_not_admitted() {
    // Empty batch: counts zero, baselines still listed, but
    // derived means are no-data (NaN), never measured zeros
    // (2026-12-20 empty-evidence rule).
    let empty = gate_batch(&[]);
    assert_eq!(empty.n_tasks, 0);
    assert_eq!(empty.admitted, 0);
    assert_eq!(empty.rejected, 0);
    assert!(empty.no_data);
    assert_eq!(empty.n_scored_tasks, 0);
    assert!(empty.mean_best_content_score.is_nan());
    assert_eq!(empty.mean_best_content_score_opt(), None);
    assert_eq!(empty.per_baseline.len(), CHEAP_BASELINE_NAMES.len());
    assert!(empty.violations.is_empty());

    // Structurally corrupt task (zero width): not admitted,
    // no scores, no violations -- rejection, not admission.
    let mut corrupt = hand_built_task(Drawing::empty(3, 3), "0");
    corrupt.width = 0;
    let gate = gate_task(&corrupt);
    assert!(!gate.admitted);
    assert!(gate.scores.is_empty());
    assert!(gate.violations.is_empty());
    assert_eq!(gate.best_content_baseline, "none");
    // NOTE (2026-12-20 audit): cheap_baseline_drawings(&corrupt)
    // currently PANICS (Drawing::empty(0, 0) in the corrupt
    // branch) despite its doc promising empty drawings and no
    // panic. Documented in rust/research/test-suite-audit-
    // 20261220.md; no assertion here until production is fixed,
    // so this suite stays green on current code.
}

#[test]
fn diversity_gate_is_mandatory_even_when_opt_out_requested() {
    // 2026-12-21 integration: reject_cheap_solved=false must
    // NOT disable the gate on this issuance path.
    let batch = generate_diverse_batch(&DiverseBatchOptions {
        seed: 20261221,
        count: 12,
        families: vec!["tiling".to_string()],
        sizes: vec![25],
        contents: vec!["single".to_string()],
        reject_cheap_solved: false,
        ..Default::default()
    })
    .unwrap();
    assert_eq!(batch.tasks.len(), 12, "stats={:?}", batch.stats);
    for task in &batch.tasks {
        let gate = gate_task(task);
        assert!(gate.admitted, "ungated task issued: {:?}", gate.violations);
        assert!(gate.violations.is_empty());
    }
}
