//! Reproducible anti-shortcut admission + variant-drop audit
//! on a stratified diverse batch. Run:
//! `cargo run --release -p engine-complexity --example shortcut_gate_measure`
//! Optional args: `[count] [seed]` (default 120, 20261218 --
//! the diversity batch seed, so count=120 is its prefix).

use engine_complexity::diversity::{
    generate_diverse_batch, uncovered_rule_kinds, DiverseBatchOptions,
};
use engine_complexity::shortcut_gate::{audit_variants, gate_batch, VariantOptions};
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let count: usize = args.first().and_then(|a| a.parse().ok()).unwrap_or(120);
    let seed: u64 = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(20261218);

    let t0 = Instant::now();
    let batch = generate_diverse_batch(&DiverseBatchOptions {
        seed,
        count,
        ..Default::default()
    })
    .expect("diverse batch options are valid");
    println!(
        "batch: requested={count} issued={} shortfall={} seed={seed} gen_elapsed={:.2}s",
        batch.tasks.len(),
        batch.shortfall(),
        t0.elapsed().as_secs_f64()
    );
    println!("{}", batch.report.summary());

    let t1 = Instant::now();
    let gate = gate_batch(&batch.tasks);
    println!("\n== anti-shortcut admission gate (cheap baselines) ==");
    println!("{}", gate.summary());
    println!(
        "{:<26} {:>6} {:>12} {:>12} {:>12} {:>12} {:>14}",
        "baseline",
        "solves",
        "mean_content",
        "max_content",
        "mean_rules",
        "max_rules",
        "mean_contentful"
    );
    for b in &gate.per_baseline {
        println!(
            "{:<26} {:>6} {:>12.4} {:>12.4} {:>12.4} {:>12.4} {:>14.4}",
            b.name,
            b.solves,
            b.mean_content_score,
            b.max_content_score,
            b.mean_rules_share,
            b.max_rules_share,
            b.mean_contentful_share
        );
    }
    if gate.violations.is_empty() {
        println!("violations: none (no cheap baseline solves any task exactly)");
    } else {
        for (task_id, baseline) in &gate.violations {
            println!("VIOLATION task={task_id} baseline={baseline}");
        }
    }
    if gate.uniqueness_broken.is_empty() {
        println!("uniqueness_broken: none");
    } else {
        for (task_id, baseline) in &gate.uniqueness_broken {
            println!("UNIQUENESS BROKEN task={task_id} baseline={baseline}");
        }
    }
    // Near-misses: the five tasks a cheap baseline gets closest
    // to, named so they can be inspected, not averaged away.
    let mut near: Vec<_> = gate.task_gates.iter().collect();
    near.sort_by(|a, b| b.best_content_score.total_cmp(&a.best_content_score));
    println!("closest cheap approaches (top 5 by best content):");
    for g in near.iter().take(5) {
        println!(
            "  {} {}x{} best={} content={:.4} rules_share={:.4} contentful_share={:.4} admitted={}",
            g.task_id,
            g.width,
            g.height,
            g.best_content_baseline,
            g.best_content_score,
            g.best_rules_share,
            g.best_contentful_share,
            g.admitted
        );
    }
    println!("gate_elapsed={:.2}s", t1.elapsed().as_secs_f64());

    let t2 = Instant::now();
    let variants = audit_variants(&batch.tasks, &VariantOptions::default());
    println!("\n== variant drop (relabel / mirror_h / transpose / rotate90) ==");
    for aggregate in &variants.aggregates {
        println!("{}", aggregate.summary());
        for (reason, n) in &aggregate.invalid_reasons {
            println!("  inapplicable x{n}: {reason}");
        }
    }
    // Every failure is named: ideal not satisfying, uniqueness
    // not re-proven, or a cheap solve appearing on a variant.
    let mut failures = 0usize;
    for outcome in &variants.outcomes {
        if !outcome.applicable {
            continue;
        }
        if !outcome.ideal_satisfies_all
            || !outcome.uniqueness_reproven
            || !outcome.cheap_solves.is_empty()
        {
            failures += 1;
            println!(
                "VARIANT ISSUE task={} variant={} ideal_ok={} prove={} cheap_solves={:?}",
                outcome.task_id,
                outcome.variant,
                outcome.ideal_satisfies_all,
                outcome.prove_status,
                outcome.cheap_solves
            );
        }
    }
    println!(
        "variant issues named above: {failures}; variant_elapsed={:.2}s",
        t2.elapsed().as_secs_f64()
    );
    // Largest shortcut jump per variant, named.
    for aggregate in &variants.aggregates {
        if let Some(worst) = variants
            .outcomes
            .iter()
            .filter(|o| o.variant == aggregate.variant && o.applicable)
            .max_by(|a, b| a.rules_share_delta.total_cmp(&b.rules_share_delta))
        {
            println!(
                "largest rules-share jump {}: task={} content_delta={:.6} rules_delta={:.6}",
                aggregate.variant, worst.task_id, worst.content_delta, worst.rules_share_delta
            );
        }
    }

    // Why transpose/rotate90 inapplicability is only the pyramid
    // shape in this batch: census of adjacency direction/radius.
    let mut adjacency: std::collections::BTreeMap<String, usize> = Default::default();
    for task in &batch.tasks {
        for rule in &task.rules {
            if rule.kind.starts_with("adjacency") {
                *adjacency
                    .entry(format!(
                        "{} direction={} radius={}",
                        rule.kind,
                        rule.get("direction"),
                        rule.get("radius")
                    ))
                    .or_default() += 1;
            }
        }
    }
    println!("adjacency census: {adjacency:?}");

    // Admission enforced at generation: same seed/count, cheap-
    // solved candidates rejected and retried within the stratum.
    let t3 = Instant::now();
    let enforced = generate_diverse_batch(&DiverseBatchOptions {
        seed,
        count,
        reject_cheap_solved: true,
        ..Default::default()
    })
    .expect("diverse batch options are valid");
    let enforced_gate = gate_batch(&enforced.tasks);
    println!("\n== admission enforced at generation (reject_cheap_solved) ==");
    println!(
        "attempted={} issued={} shortfall={} rejected_shortcut={} rejected_unproven={} dup={} near_dup={} accounting_ok={} elapsed={:.2}s",
        enforced.stats.attempted,
        enforced.tasks.len(),
        enforced.shortfall(),
        enforced.stats.rejected_shortcut,
        enforced.stats.rejected_unproven,
        enforced.stats.rejected_duplicate,
        enforced.stats.rejected_near_duplicate,
        enforced.stats.accounting_ok(),
        t3.elapsed().as_secs_f64()
    );
    println!("{}", enforced_gate.summary());
    println!(
        "uncovered_rule_kinds={:?}",
        uncovered_rule_kinds(&enforced.tasks)
    );
    println!("{}", enforced.report.summary());
    println!("total_elapsed={:.2}s", t0.elapsed().as_secs_f64());
}
