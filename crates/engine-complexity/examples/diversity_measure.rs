//! Reproducible diversity measurement: naive default sampling
//! vs the stratified diverse batch, same task count, plus
//! per-family yield/rejection. Run:
//! `cargo run --release -p engine-complexity --example diversity_measure`
//!
//! INTERNAL OPERATOR MEASUREMENT ONLY (aggregate statistics
//! over seeded batches; never send to a model being measured).
//! Takes no arguments (audit 2026-12-20: arguments used to be
//! silently ignored, so a requested seed/count still produced
//! this fixed measurement).

use engine_complexity::diversity::{
    diversity_report, generate_diverse_batch, held_out_combo_report, partition_held_out,
    space_bounds, thinking_cost_separation, uncovered_families, uncovered_rule_kinds,
    DiverseBatchOptions, GenerationStats,
};
use engine_generation::drawing::{
    generate_propagation_task, generate_task, GenerateOptions, PropagationOptions,
    PROPAGATION_FAMILIES,
};
use engine_uniqueness::propagate::prove_unique;

/// Format an optional rate: `no_data` when undefined, never
/// a numeric 0/NaN dressed as a measurement.
fn fmt_rate(value: Option<f64>) -> String {
    match value {
        // A non-finite rate is no data, never a bare NaN/inf
        // dressed as a measurement (fuzz round 2).
        Some(v) if v.is_finite() => format!("{v:.4}"),
        _ => "no_data".to_string(),
    }
}

fn main() {
    if std::env::args().len() > 1 {
        eprintln!("usage: diversity_measure  (no arguments; fixed seeded measurement)");
        std::process::exit(2);
    }
    let count = 240usize;
    // Naive baseline: default options, consecutive seeds.
    let mut stats = GenerationStats::default();
    let mut tasks = Vec::new();
    for seed in 0..count as u64 {
        stats.attempted += 1;
        match generate_propagation_task(&PropagationOptions {
            seed: Some(seed),
            ..Default::default()
        }) {
            Ok(Some(task)) => {
                stats.issued += 1;
                tasks.push(task);
            }
            Ok(None) => stats.rejected_unproven += 1,
            Err(_) => stats.errors += 1,
        }
    }
    println!("== naive default sampling, seeds 0..{count} ==");
    println!(
        "attempted={} issued={} rejected_unproven={} errors={} yield={}",
        stats.attempted,
        stats.issued,
        stats.rejected_unproven,
        stats.errors,
        fmt_rate(stats.yield_rate_opt())
    );
    println!("{}", diversity_report(&tasks).summary());
    println!(
        "naive uncovered_rule_kinds={:?} (default path unchanged)",
        uncovered_rule_kinds(&tasks)
    );

    // Stratified diverse batch, same count.
    let batch = generate_diverse_batch(&DiverseBatchOptions {
        seed: 20261218,
        count,
        ..Default::default()
    })
    .unwrap_or_else(|e| {
        eprintln!("diversity_measure: diverse batch failed: {e}");
        std::process::exit(1)
    });
    println!("\n== stratified diverse batch, count={count} ==");
    println!(
        "attempted={} issued={} shortfall={} rejected_unproven={} dup={} near_dup={} held_out={} privilege={} errors={} yield={} rejection={} accounting_ok={}",
        batch.stats.attempted,
        batch.stats.issued,
        batch.shortfall(),
        batch.stats.rejected_unproven,
        batch.stats.rejected_duplicate,
        batch.stats.rejected_near_duplicate,
        batch.stats.rejected_held_out,
        batch.stats.rejected_privilege,
        batch.stats.errors,
        fmt_rate(batch.stats.yield_rate_opt()),
        fmt_rate(batch.stats.rejection_rate_opt()),
        batch.stats.accounting_ok()
    );
    println!("failed_strata={:?}", batch.failed_strata);
    println!(
        "uncovered_rule_kinds={:?} uncovered_families={:?}",
        uncovered_rule_kinds(&batch.tasks),
        uncovered_families(&batch.tasks)
    );
    println!("{}", batch.report.summary());
    // Extra rule kinds: per-kind task presence, and the honest
    // redundancy measure -- how often the proof still closes
    // with percentage/mixed/adjacency_require removed (they are
    // prompt/scoring coverage, not proof load; see DIVERSITY.md).
    for kind in ["percentage", "mixed", "adjacency_require", "count"] {
        let present = batch
            .tasks
            .iter()
            .filter(|t| t.rules.iter().any(|r| r.kind == kind))
            .count();
        println!("presence {kind}: {present}/{}", batch.tasks.len());
    }
    let mut still_proven = 0usize;
    for task in &batch.tasks {
        let stripped: Vec<_> = task
            .rules
            .iter()
            .filter(|r| {
                !matches!(
                    r.kind.as_str(),
                    "percentage" | "mixed" | "adjacency_require"
                )
            })
            .cloned()
            .collect();
        let result = prove_unique(
            &stripped,
            &task.ideal,
            task.width,
            task.height,
            &task.allowed_colors,
            &task.allowed_symbols,
            true,
        );
        if result.status == "proven" {
            still_proven += 1;
        }
    }
    println!(
        "extra-kind redundancy: proof still closes without percentage/mixed/adjacency_require on {still_proven}/{} tasks",
        batch.tasks.len()
    );

    // Held-out combinations: reserve 1/4 of combinations.
    let (issued, held) = partition_held_out(&batch.tasks, 4, 0);
    let leak = held_out_combo_report(&issued, &held);
    println!(
        "\nheld-out partition mod4: issued_tasks={} held_tasks={} {}",
        issued.len(),
        held.len(),
        leak.summary()
    );

    println!("\n== astronomical space bounds (enumeration/memorisation only) ==");
    for size in [5usize, 9, 13, 21, 33, 50] {
        println!("{}", space_bounds(size, size, 4, 4).summary());
    }
    if let Some(task) = batch.tasks.first() {
        println!("{}", thinking_cost_separation(task).summary());
    }

    // Stability: a second seed, and a held-out-reserved batch.
    for (label, opts) in [
        (
            "second seed",
            DiverseBatchOptions {
                seed: 777,
                count: 120,
                ..Default::default()
            },
        ),
        (
            "held-out reserved mod4",
            DiverseBatchOptions {
                seed: 20261218,
                count: 120,
                held_out_modulus: Some(4),
                ..Default::default()
            },
        ),
        (
            "rectangular",
            DiverseBatchOptions {
                seed: 5,
                count: 90,
                size_pairs: vec![(9, 13), (17, 11), (21, 9), (13, 25), (25, 13)],
                ..Default::default()
            },
        ),
    ] {
        let b = generate_diverse_batch(&opts).unwrap_or_else(|e| {
            eprintln!("diversity_measure: batch failed: {e}");
            std::process::exit(1)
        });
        println!(
            "\n== {label} ==\nattempted={} issued={} shortfall={} dup={} near_dup={} held_out_rejected={} yield={}",
            b.stats.attempted, b.stats.issued, b.shortfall(), b.stats.rejected_duplicate,
            b.stats.rejected_near_duplicate, b.stats.rejected_held_out,
            fmt_rate(b.stats.yield_rate_opt())
        );
        println!("{}", b.report.summary());
        println!("uncovered_rule_kinds={:?}", uncovered_rule_kinds(&b.tasks));
    }

    // Legacy exhaustive generator, same measurement (its tasks
    // carry no propagation family; shape is the honest label).
    let mut legacy = Vec::new();
    let mut legacy_errors = 0usize;
    for seed in 0..120u64 {
        match generate_task(&GenerateOptions {
            seed: Some(seed),
            ..Default::default()
        }) {
            Ok(task) => legacy.push(task),
            Err(_) => legacy_errors += 1,
        }
    }
    println!("\n== legacy generate_task, seeds 0..120, errors={legacy_errors} ==");
    println!("{}", diversity_report(&legacy).summary());
    println!("uncovered_rule_kinds={:?}", uncovered_rule_kinds(&legacy));

    // Per-family/content/size yield (rejection surface).
    println!("\n== yield per family/content/size, 20 seeds each ==");
    for family in PROPAGATION_FAMILIES {
        for content in ["single", "multi"] {
            for size in [5usize, 9, 13, 21, 33] {
                let (mut ok, mut none, mut err) = (0, 0, 0);
                for seed in 0..20u64 {
                    let opts = PropagationOptions {
                        seed: Some(seed * 7919 + size as u64),
                        width: Some(size),
                        height: Some(size),
                        family: Some(family.to_string()),
                        content: Some(content.to_string()),
                        ..Default::default()
                    };
                    match generate_propagation_task(&opts) {
                        Ok(Some(_)) => ok += 1,
                        Ok(None) => none += 1,
                        Err(_) => err += 1,
                    }
                }
                println!("{family} {content} {size}x{size}: issued={ok}/20 none={none} err={err}");
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    // Correspondence for lean/EmpiricalExamples.lean:
    // no-data discipline (None/non-finite -> no_data marker,
    // never numeric zero/NaN).
    #[test]
    fn fmt_rate_no_data_discipline() {
        assert_eq!(fmt_rate(None), "no_data");
        assert_eq!(fmt_rate(Some(f64::NAN)), "no_data");
        assert_eq!(fmt_rate(Some(f64::INFINITY)), "no_data");
        assert_eq!(fmt_rate(Some(0.0)), "0.0000");
        assert_eq!(fmt_rate(Some(0.5)), "0.5000");
    }
}
