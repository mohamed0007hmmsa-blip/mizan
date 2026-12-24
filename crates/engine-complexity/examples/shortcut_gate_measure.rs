//! Reproducible anti-shortcut admission + variant-drop audit
//! on a stratified diverse batch. Run:
//! `cargo run --release -p engine-complexity --example shortcut_gate_measure`
//! Optional args: `[count] [seed]` (default 120, 20261218 --
//! the diversity batch seed, so count=120 is its prefix).
//!
//! INTERNAL OPERATOR MEASUREMENT ONLY: violations and
//! near-misses are named by `task_id`. Never send this output
//! to a model being measured. Arguments are strict (audit
//! 2026-12-20): unparseable/extra arguments are a usage error
//! (exit 2), never a silent fall-back to count=120/seed=
//! 20261218; count must be positive (0 used to panic).

use engine_complexity::diversity::{
    generate_diverse_batch, uncovered_rule_kinds, DiverseBatchOptions,
};
use engine_complexity::shortcut_gate::{
    audit_variants, gate_batch, BaselineAggregate, BatchGateReport, VariantOptions, VariantReport,
};
use std::time::Instant;

const USAGE: &str = "usage: shortcut_gate_measure [count] [seed]";

fn parse_args(args: &[String]) -> Result<(usize, u64), String> {
    if args.len() > 2 {
        return Err(USAGE.into());
    }
    let count = match args.first() {
        None => 120,
        Some(a) => a
            .parse::<usize>()
            .map_err(|_| format!("count must be a positive integer, got {a:?}\n{USAGE}"))?,
    };
    if count == 0 {
        return Err(format!("count must be positive\n{USAGE}"));
    }
    if count > 100_000 {
        return Err(format!("count must be <= 100000\n{USAGE}"));
    }
    let seed = match args.get(1) {
        None => 20261218,
        Some(a) => a
            .parse::<u64>()
            .map_err(|_| format!("seed must be a non-negative integer, got {a:?}\n{USAGE}"))?,
    };
    Ok((count, seed))
}

/// Render an optional statistic: measured values keep their
/// exact fixed-precision form; no data renders the explicit
/// `no_data` marker, never bare `NaN` (2026-12-20
/// direct-field consumer audit). All report fields below are
/// read through their `*_opt` accessors, not the raw `f64`s.
fn fmt_opt(value: Option<f64>, prec: usize, width: usize) -> String {
    match value {
        Some(v) if v.is_finite() => format!("{v:>width$.prec$}"),
        // Non-finite is no data, never bare NaN (fuzz round 2).
        _ => format!("{:>width$}", "no_data"),
    }
}

fn baseline_row(b: &BaselineAggregate) -> String {
    format!(
        "{:<26} {:>6} {} {} {} {} {}",
        b.name,
        b.solves,
        fmt_opt(b.mean_content_score_opt(), 4, 12),
        fmt_opt(b.max_content_score_opt(), 4, 12),
        fmt_opt(b.mean_rules_share_opt(), 4, 12),
        fmt_opt(b.max_rules_share_opt(), 4, 12),
        fmt_opt(b.mean_contentful_share_opt(), 4, 14)
    )
}

/// "No violations" is a claim about scored tasks only: with
/// zero scored tasks it is `no_data`, never a measured none;
/// with a partial denominator the denominator is named.
fn violations_none_line(gate: &BatchGateReport) -> String {
    if gate.no_data || gate.n_scored_tasks == 0 {
        format!(
            "violations: no_data (scored_tasks=0/{}; no task was scored, so no violation claim)",
            gate.n_tasks
        )
    } else if gate.n_scored_tasks < gate.n_tasks {
        format!(
            "violations: none among scored (scored_tasks={}/{}; \
             no cheap baseline solves any scored task exactly)",
            gate.n_scored_tasks, gate.n_tasks
        )
    } else {
        "violations: none (no cheap baseline solves any task exactly)".to_string()
    }
}

fn uniqueness_none_line(gate: &BatchGateReport) -> String {
    if gate.no_data || gate.n_scored_tasks == 0 {
        format!(
            "uniqueness_broken: no_data (scored_tasks=0/{}; no task was scored)",
            gate.n_tasks
        )
    } else if gate.n_scored_tasks < gate.n_tasks {
        format!(
            "uniqueness_broken: none among scored (scored_tasks={}/{})",
            gate.n_scored_tasks, gate.n_tasks
        )
    } else {
        "uniqueness_broken: none".to_string()
    }
}

/// Near-misses over scored tasks only: a no-data task has no
/// best score to rank (its raw NaN sorted first under
/// `total_cmp` and printed as the closest approach).
fn near_miss_lines(gate: &BatchGateReport) -> Vec<String> {
    let mut near: Vec<_> = gate
        .task_gates
        .iter()
        .filter(|g| g.best_content_score_opt().is_some())
        .collect();
    near.sort_by(|a, b| {
        b.best_content_score_opt()
            .partial_cmp(&a.best_content_score_opt())
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    let partial = gate.n_scored_tasks < gate.n_tasks;
    let mut lines = vec![if partial {
        format!(
            "closest cheap approaches (top 5 by best content, scored_tasks={}/{}):",
            gate.n_scored_tasks, gate.n_tasks
        )
    } else {
        "closest cheap approaches (top 5 by best content):".to_string()
    }];
    if near.is_empty() {
        lines.push(format!("  no_data (scored_tasks=0/{})", gate.n_tasks));
    }
    for g in near.iter().take(5) {
        lines.push(format!(
            "  {} {}x{} best={} content={} rules_share={} contentful_share={} admitted={}",
            g.task_id,
            g.width,
            g.height,
            g.best_content_baseline,
            fmt_opt(g.best_content_score_opt(), 4, 0),
            fmt_opt(g.best_rules_share_opt(), 4, 0),
            fmt_opt(g.best_contentful_share_opt(), 4, 0),
            g.admitted
        ));
    }
    lines
}

/// Zero variant failures over zero applicable variants is no
/// evidence, not a pass. (Partial applicability is the
/// normal valid case here -- each aggregate summary above
/// already names its applicable denominator -- so that
/// line is unchanged.)
fn variant_issues_line(failures: usize, variants: &VariantReport) -> String {
    let applicable: usize = variants.aggregates.iter().map(|a| a.applicable).sum();
    let attempted: usize = variants.aggregates.iter().map(|a| a.attempted).sum();
    if applicable == 0 {
        format!(
            "variant issues named above: no_data (applicable=0/{attempted}; \
             0 failures over no applicable variant is not a pass)"
        )
    } else {
        format!("variant issues named above: {failures}")
    }
}

/// Largest jump per variant over outcomes with measured
/// deltas; a variant with none says `no_data` instead of
/// silently printing nothing.
fn largest_jump_lines(variants: &VariantReport) -> Vec<String> {
    let mut lines = Vec::new();
    for aggregate in &variants.aggregates {
        let worst = variants
            .outcomes
            .iter()
            .filter(|o| {
                o.variant == aggregate.variant
                    && o.applicable
                    && o.rules_share_delta_opt().is_some()
                    && o.content_delta_opt().is_some()
            })
            .max_by(|a, b| {
                a.rules_share_delta_opt()
                    .partial_cmp(&b.rules_share_delta_opt())
                    .unwrap_or(std::cmp::Ordering::Equal)
            });
        match worst {
            Some(worst) => lines.push(format!(
                "largest rules-share jump {}: task={} content_delta={} rules_delta={}",
                aggregate.variant,
                worst.task_id,
                fmt_opt(worst.content_delta_opt(), 6, 0),
                fmt_opt(worst.rules_share_delta_opt(), 6, 0)
            )),
            None => lines.push(format!(
                "largest rules-share jump {}: no_data (applicable={}/{})",
                aggregate.variant, aggregate.applicable, aggregate.attempted
            )),
        }
    }
    lines
}

fn main() {
    // args_os: env::args panics on a non-UTF-8 argument.
    let args: Vec<String> = match std::env::args_os()
        .skip(1)
        .map(|a| a.into_string())
        .collect::<Result<Vec<_>, _>>()
    {
        Ok(a) => a,
        Err(_) => {
            eprintln!("shortcut_gate_measure: argument is not valid UTF-8");
            std::process::exit(2);
        }
    };
    let (count, seed) = match parse_args(&args) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("shortcut_gate_measure: {e}");
            std::process::exit(2);
        }
    };

    let t0 = Instant::now();
    let batch = generate_diverse_batch(&DiverseBatchOptions {
        seed,
        count,
        ..Default::default()
    })
    .unwrap_or_else(|e| {
        eprintln!("shortcut_gate_measure: diverse batch failed: {e}");
        std::process::exit(1)
    });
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
        println!("{}", baseline_row(b));
    }
    if gate.violations.is_empty() {
        println!("{}", violations_none_line(&gate));
    } else {
        for (task_id, baseline) in &gate.violations {
            println!("VIOLATION task={task_id} baseline={baseline}");
        }
    }
    if gate.uniqueness_broken.is_empty() {
        println!("{}", uniqueness_none_line(&gate));
    } else {
        for (task_id, baseline) in &gate.uniqueness_broken {
            println!("UNIQUENESS BROKEN task={task_id} baseline={baseline}");
        }
    }
    // Near-misses: the five tasks a cheap baseline gets closest
    // to, named so they can be inspected, not averaged away.
    for line in near_miss_lines(&gate) {
        println!("{line}");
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
        "{}; variant_elapsed={:.2}s",
        variant_issues_line(failures, &variants),
        t2.elapsed().as_secs_f64()
    );
    // Largest shortcut jump per variant, named.
    for line in largest_jump_lines(&variants) {
        println!("{line}");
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
    .unwrap_or_else(|e| {
        eprintln!("shortcut_gate_measure: diverse batch failed: {e}");
        std::process::exit(1)
    });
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

#[cfg(test)]
mod tests {
    use super::*;

    fn args(v: &[&str]) -> Vec<String> {
        v.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn defaults_and_valid_args_unchanged() {
        assert_eq!(parse_args(&args(&[])), Ok((120, 20261218)));
        assert_eq!(parse_args(&args(&["2", "5"])), Ok((2, 5)));
    }

    #[test]
    fn empty_gate_and_variants_render_no_data_not_nan_or_none() {
        // Direct-field consumer audit (2026-12-20): an empty
        // or all-corrupt batch used to print bare NaN cells,
        // "violations: none" as if measured, a near-miss
        // header with nothing under it, "issues: 0", and no
        // largest-jump line at all.
        let gate = gate_batch(&[]);
        assert!(gate.no_data);
        for b in &gate.per_baseline {
            let row = baseline_row(b);
            assert!(row.contains("no_data"), "{row}");
            assert!(!row.contains("NaN"), "{row}");
        }
        let line = violations_none_line(&gate);
        assert!(line.contains("no_data"), "{line}");
        assert!(!line.contains("none (no cheap"), "{line}");
        let line = uniqueness_none_line(&gate);
        assert!(line.contains("no_data"), "{line}");
        let near = near_miss_lines(&gate).join("\n");
        assert!(near.contains("no_data"), "{near}");
        assert!(!near.contains("NaN"), "{near}");
        let variants = audit_variants(&[], &VariantOptions::default());
        let line = variant_issues_line(0, &variants);
        assert!(line.contains("no_data"), "{line}");
        let jumps = largest_jump_lines(&variants);
        assert_eq!(jumps.len(), variants.aggregates.len());
        for line in &jumps {
            assert!(line.contains("no_data"), "{line}");
            assert!(!line.contains("NaN"), "{line}");
        }
    }

    #[test]
    fn mixed_batch_near_misses_exclude_no_data_tasks() {
        // One scored task + one corrupt (no-data) task: the
        // corrupt task's NaN best score sorted FIRST under
        // total_cmp and printed as the closest approach.
        let batch = generate_diverse_batch(&DiverseBatchOptions {
            seed: 20261218,
            count: 1,
            ..Default::default()
        })
        .unwrap();
        assert_eq!(batch.tasks.len(), 1);
        let mut corrupt = batch.tasks[0].clone();
        corrupt.task_id = "corrupt-no-data".to_string();
        corrupt.width = 0;
        let gate = gate_batch(&[batch.tasks[0].clone(), corrupt]);
        assert_eq!(gate.n_scored_tasks, 1);
        let near = near_miss_lines(&gate).join("\n");
        assert!(!near.contains("corrupt-no-data"), "{near}");
        assert!(!near.contains("NaN"), "{near}");
        assert!(near.contains("scored_tasks=1/2"), "{near}");
        for b in &gate.per_baseline {
            let row = baseline_row(b);
            assert!(!row.contains("NaN"), "{row}");
            assert!(!row.contains("no_data"), "{row}");
        }
        if gate.violations.is_empty() {
            let line = violations_none_line(&gate);
            assert!(line.contains("scored_tasks=1/2"), "{line}");
        }
        if gate.uniqueness_broken.is_empty() {
            let line = uniqueness_none_line(&gate);
            assert!(line.contains("scored_tasks=1/2"), "{line}");
        }
    }

    #[test]
    fn bad_args_rejected_not_defaulted() {
        for v in [
            vec!["abc"],
            vec!["0"],
            vec!["2", "xyz"],
            vec!["2", "5", "extra"],
            vec!["-1"],
        ] {
            assert!(parse_args(&args(&v)).is_err(), "accepted {v:?}");
        }
    }

    #[test]
    fn empirical_laws_parse_args_and_fmt_opt() {
        // Correspondence for lean/EmpiricalExamples.lean.
        assert_eq!(parse_args(&[]).unwrap(), (120, 20261218));
        assert_eq!(parse_args(&["5".into(), "7".into()]).unwrap(), (5, 7));
        for bad in [
            vec!["0".to_string()],
            vec!["100001".to_string()],
            vec!["x".to_string()],
            vec!["5".to_string(), "7".to_string(), "9".to_string()],
        ] {
            assert!(parse_args(&bad).is_err(), "{bad:?}");
        }
        assert_eq!(fmt_opt(None, 4, 0), "no_data");
        assert_eq!(fmt_opt(Some(f64::NAN), 4, 0), "no_data");
        assert_eq!(fmt_opt(Some(0.5), 4, 0), "0.5000");
    }
}
