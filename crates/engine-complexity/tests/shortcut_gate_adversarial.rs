//! Adversarial checks for the anti-shortcut admission gate and
//! variant-drop audit on real generated batches: accounting
//! invariants, determinism, and the privilege that a variant
//! never inherits uniqueness -- it is re-proven or reported.

use engine_complexity::diversity::{generate_diverse_batch, DiverseBatchOptions};
use engine_complexity::shortcut_gate::{
    audit_variants, gate_batch, LayoutTransform, VariantOptions, CHEAP_BASELINE_NAMES,
};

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
    // Deterministic: same batch, same report numbers.
    let again = gate_batch(&tasks);
    assert_eq!(again.admitted, gate.admitted);
    assert_eq!(again.violations, gate.violations);
    assert_eq!(again.mean_best_content_score, gate.mean_best_content_score);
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
        assert!(aggregate.uniqueness_reproven <= aggregate.applicable);
        assert!(aggregate.new_cheap_solve_tasks <= aggregate.cheap_solve_tasks);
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
    }
}
