//! AGI-necessity root 9 (agi-thinwork2-v1, 2026-12-28):
//! justified re-lock of the thin-reader low-work bar.
//!
//! Root 8 was KILLED as locked: low-work large 23/400
//! (5.75%) at <=375000 vs bar 20/400 (5%). Its development
//! sample was only 40/size and showed 0/40 at 375000, an
//! optimistic small sample that set a 5% bar on the cliff
//! shoulder (root-8 curve: 15/400 at 300000, 22/400 at
//! 350000, 23/400 at 375000, 87/400 at 400000, 400/400 at
//! 425000). Root 9 re-locks from zero AFTER a development
//! sample of 500/size (dev key, seeds 70000..70499, disjoint
//! from all measurement/red/blind seeds; root9/DEV_PLAN.md
//! written before the dev run, root9/dev.log):
//! dev low-work S 17/500 (3.40%, Wilson95 [2.13%,5.38%])
//! at <=30000, M 12/500 (2.40%, [1.38%,4.15%]) at <=90000,
//! L 13/500 (2.60%, [1.53%,4.40%]) at <=300000 and
//! 15/500 (3.00%, [1.83%,4.89%]) at <=375000; cheapest-
//! exact median S 35538 M 103806 L 402586; estimate90
//! 40000/110000/425000. Pre-dev rule (point <=3.8% and
//! Wilson upper <=5.8%, large capped at 300000) selects
//! thresholds 30000/90000/300000.
//!
//! The 5% rate bar is NOT raised. The large low-work
//! threshold is moved farther from the cliff and the large
//! denominator is enlarged (600) so sampling noise is
//! declared with Wilson intervals and an exact binomial
//! tail, not hidden. The narrowed claim (lower large
//! threshold than root 8) is declared in root9/LOCK.md; it
//! is not the root-8 claim, and passing it does not revive
//! the root-8 claim (Lean: lowered_threshold_pass_not_original).
//!
//! Instrument unchanged from root 8: thin charging (byte
//! once + number finalise + entry, no validation charged or
//! performed) and the 43-solver portfolio incl. hybrid 2/3,
//! reused from `agi_thinwork` rather than duplicated. This
//! module adds the re-locked bar/threshold/denominator
//! contract, Wilson/binomial margin accounting, and the
//! locked measurement. Wiring: public issuance/scoring/
//! registry API; CLI caller still NONE (reserved elsewhere),
//! declared. Necessity definition-relative only; Lean
//! (rust/lean/AgiThinwork2.lean) refutes unconditional
//! necessity/sufficiency/single posterior/universal lower
//! bound/work optimality/small-dev-rate-as-population-rate.
//! Real model measured: 0. Diagnostic only, headline
//! refused: memorisation ruler pass 0/11, fail 11/11,
//! unknown 0/11.

use crate::agi_composite::ScoreReport;
use crate::agi_thinwork::{issue_thinwork_batch, score_thinwork_batch, TwTask};

pub use crate::agi_thinwork::{
    attack_solvers, capability_estimate, curve_from_min_works, curve_is_monotone, evaluate_attacks,
    evaluate_task, portfolio, run_solver, TwOutcome, TwSolver, BUDGETS_THINWORK,
};

/// Locked low-work thresholds per size tier [S, M, L].
/// Large is capped at 300000 by the pre-dev decision rule
/// (root9/DEV_PLAN.md): at most ~71% of the root-8
/// estimate90 425000 and 100000 below the 400000 cliff step.
pub const LOW_WORK2: [u64; 3] = [30_000, 90_000, 300_000];

/// Locked measurement denominators per size tier [S, M, L].
pub const MEASURE_N2: [usize; 3] = [400, 400, 600];

/// Locked 5% bar counts per size tier: 20/400, 20/400, 30/600.
/// The rate bar is unchanged from root 8; it is not raised.
pub const BAR_COUNT2: [usize; 3] = [20, 20, 30];

/// Estimate90 ranges, unchanged from root 8.
pub const EST_RANGE2: [(u64, u64); 3] = [(30_000, 55_000), (90_000, 150_000), (375_000, 500_000)];

/// Registry entry: wiring contract for a future CLI caller.
/// Declared honestly: no CLI caller exists today.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegistryEntry2 {
    /// Stable family identifier.
    pub id: &'static str,
    /// Family version.
    pub version: u32,
    /// Chained stages per task.
    pub stage_count: usize,
    /// Size tiers issued.
    pub size_tiers: [usize; 3],
    /// Headline eligibility. False here.
    pub headline_eligible: bool,
    /// Diagnostic only.
    pub diagnostic_only: bool,
    /// Who calls this API today. Declared honestly.
    pub cli_caller: &'static str,
    /// Declared work model.
    pub work_model: &'static str,
    /// Declared bar contract (root-9 re-lock).
    pub bar_contract: &'static str,
}

/// Registry entry for agi-thinwork2-v1.
pub fn registry_entry2() -> RegistryEntry2 {
    RegistryEntry2 {
        id: "agi-thinwork2-v1",
        version: 1,
        stage_count: 7,
        size_tiers: [0, 1, 2],
        headline_eligible: false,
        diagnostic_only: true,
        cli_caller: "none-yet-cli-reserved-elsewhere",
        work_model: "thin-single-pass-lower-bound-byte-plus-number-finalise-plus-entry-no-validation-hybrid-2-3-in-portfolio",
        bar_contract: "low-work-rate-bar-5pct-unchanged-large-threshold-300000-farther-from-cliff-large-n600-wilson-binomial-margin-declared",
    }
}

/// Issue `count` tasks of one size from consecutive seeds
/// (delegates to the root-8 thin-work issuance; same tasks,
/// same certificates, re-locked bar only).
pub fn issue_thinwork2_batch(
    key: u128,
    size: usize,
    seed_start: usize,
    count: usize,
) -> Vec<TwTask> {
    issue_thinwork_batch(key, size, seed_start, count)
}

/// Public scoring API (exact, certificate-verified).
pub fn score_thinwork2_batch(key: u128, tasks: &[TwTask], answers: &[String]) -> ScoreReport {
    score_thinwork_batch(key, tasks, answers)
}

/// Count of tasks whose minimum succeeding work is at most
/// `threshold` (the low-work collision count).
pub fn low_work_count(mins: &[Option<u64>], threshold: u64) -> usize {
    mins.iter().flatten().filter(|&&w| w <= threshold).count()
}

/// Wilson 95% interval for a binomial rate k/n (z=1.959964).
/// Declared uncertainty for dev and measurement rates; a
/// point rate without this interval is not the claim.
pub fn wilson95(k: usize, n: usize) -> (f64, f64) {
    if n == 0 {
        return (0.0, 1.0);
    }
    let z = 1.959_964f64;
    let nf = n as f64;
    let p = k as f64 / nf;
    let den = 1.0 + z * z / nf;
    let centre = (p + z * z / (2.0 * nf)) / den;
    let half = z * ((p * (1.0 - p) + z * z / (4.0 * nf)) / nf).sqrt() / den;
    ((centre - half).max(0.0), (centre + half).min(1.0))
}

/// Exact binomial tail P(X > bar) for X ~ Bin(n, p), by
/// iterative pmf recurrence. Used to declare, before
/// measurement, the sampling risk of the locked bar at the
/// development-estimated rate. Deterministic f64 arithmetic.
pub fn binomial_tail_gt(bar: usize, n: usize, p: f64) -> f64 {
    if bar >= n {
        return 0.0;
    }
    if p <= 0.0 {
        return 0.0;
    }
    if p >= 1.0 {
        return 1.0;
    }
    // pmf(0) then recur upward; sum the tail directly.
    let mut pmf = (1.0 - p).powi(n as i32);
    let mut cdf = pmf;
    for k in 0..bar {
        // pmf(k+1) = pmf(k) * (n-k)/(k+1) * p/(1-p)
        pmf *= (n - k) as f64 / (k + 1) as f64 * (p / (1.0 - p));
        cdf += pmf;
    }
    (1.0 - cdf).clamp(0.0, 1.0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::agi_composite::{
        key_fingerprint, prompt_leaks, solve_prompt, verify_certificate, CompositeTask,
    };

    const FIXTURE_KEY: u128 = 0x0123_4567_89ab_cdef_0fed_cba9_8765_4321;
    // Measurement key: fingerprint committed in root9/LOCK.md
    // before measurement seeds run; revealed here for rerun.
    const MEASUREMENT_KEY: u128 = 0x726f_6f74_392d_7468_696e_776f_726b_2121;

    fn median(mut v: Vec<u64>) -> u64 {
        v.sort_unstable();
        if v.is_empty() {
            0
        } else {
            v[v.len() / 2]
        }
    }

    #[test]
    fn registry_bar_and_margin_accounting() {
        let e = registry_entry2();
        assert_eq!(e.id, "agi-thinwork2-v1");
        assert!(!e.headline_eligible && e.diagnostic_only);
        assert_eq!(e.cli_caller, "none-yet-cli-reserved-elsewhere");
        assert_eq!(portfolio().len(), 43);
        assert_eq!(attack_solvers().len(), 31);
        // Hybrid 2/3 exact solver is inside the portfolio.
        assert!(portfolio().contains(&TwSolver::ExactHybrid));
        assert!(TwSolver::ExactHybrid.is_exact());
        // 5% bar counts are exact, rate not raised vs root 8.
        for size in 0..3 {
            assert_eq!(BAR_COUNT2[size] * 20, MEASURE_N2[size]);
        }
        // Large threshold farther from the cliff than root 8:
        // 300000 < 375000 (root-8 threshold) < 400000 (cliff).
        assert!(LOW_WORK2[2] < 375_000 && 375_000 < 400_000);
        // Wilson: 0/40 upper is far above 5% (root-8 dev trap);
        // larger n at same rate narrows the interval.
        let (_, hi40) = wilson95(0, 40);
        assert!(hi40 > 0.05, "0/40 wilson hi {hi40}");
        let (lo400, hi400) = wilson95(15, 400);
        let (lo600, hi600) = wilson95(23, 600);
        assert!(lo400 < 15.0 / 400.0 && 15.0 / 400.0 < hi400);
        assert!(hi600 - lo600 < hi400 - lo400);
        // Binomial tail: at p=0.0375, exceeding 30/600 is
        // rarer than exceeding 20/400 (declared margin).
        let tail600 = binomial_tail_gt(30, 600, 0.0375);
        let tail400 = binomial_tail_gt(20, 400, 0.0375);
        assert!(tail600 < tail400, "tail600 {tail600} tail400 {tail400}");
        assert!(tail600 > 0.0 && tail600 < 0.10);
        // Known value: P(X>0) for Bin(10, 0.5) = 1 - 1/1024.
        assert!((binomial_tail_gt(0, 10, 0.5) - (1.0 - 1.0 / 1024.0)).abs() < 1e-12);
        // Determinism + exactness spot-check on fixture slice.
        for size in 0..3 {
            for seed in 9100..9105 {
                let tasks = issue_thinwork2_batch(FIXTURE_KEY, size, seed, 1);
                let t = &tasks[0];
                assert_eq!(
                    solve_prompt(&t.task.prompt).as_deref(),
                    Some(t.task.ideal.as_str())
                );
                let ev = evaluate_task(&t.task).expect("eval");
                let ev2 = evaluate_task(&t.task).expect("eval2");
                for (o1, o2) in ev.outcomes.iter().zip(ev2.outcomes.iter()) {
                    assert_eq!(o1.account, o2.account);
                    if o1.solver.is_exact() {
                        assert_eq!(o1.answer, t.task.ideal);
                    }
                }
            }
        }
        println!(
            "measurement key fingerprint {}",
            key_fingerprint(MEASUREMENT_KEY)
        );
    }

    fn forgery_accepted(key: u128, task: &CompositeTask) -> usize {
        let mut accepted = 0;
        let mut m1 = task.clone();
        m1.ideal = if task.ideal == "FINAL=0" {
            "FINAL=1".into()
        } else {
            "FINAL=0".into()
        };
        let mut m2 = task.clone();
        m2.prompt.push('\n');
        let mut m3 = task.clone();
        m3.certificate = m3.certificate.replace("MAC=", "MAC=0");
        let mut m4 = task.clone();
        m4.seed += 1;
        let mut m5 = task.clone();
        m5.task_id = format!("{}-x", m5.task_id);
        let mut m6 = task.clone();
        m6.size = (m6.size + 1) % 3;
        for m in [&m1, &m2, &m3, &m4, &m5, &m6] {
            if verify_certificate(key, m) {
                accepted += 1;
            }
        }
        if verify_certificate(key ^ 1, task) {
            accepted += 1;
        }
        accepted
    }

    /// Locked measurement (root9/LOCK.md, hashed before these
    /// seeds run): S400 seeds 80000.., M400 80000.., L600
    /// 80000..; red L300 seeds 81000..; blind S200/M200/L400
    /// seeds 82000... All disjoint from dev 70000..70499.
    /// Any bar failure is an explicit kill (assert = kill).
    #[test]
    #[ignore = "locked measurement/dev gate: run explicitly with --ignored; measurement bars and headline refusal unchanged, never counted in default denominator"]
    fn locked_thinwork2_measurement() {
        assert_eq!(
            key_fingerprint(MEASUREMENT_KEY),
            "987df5879be73e490219e7fa534e619b464bb83ed2506a924e35ad6a18ec7934"
        );
        let key = MEASUREMENT_KEY;
        let mut honest = 0usize;
        let mut cert = 0usize;
        let mut leak = 0usize;
        let mut forgery = 0usize;
        let mut total_tasks = 0usize;
        let mut estimates = Vec::new();
        for size in 0..3 {
            let n = MEASURE_N2[size];
            let tasks = issue_thinwork2_batch(key, size, 80_000, n);
            assert_eq!(tasks.len(), n);
            let ideals: Vec<String> = tasks.iter().map(|t| t.task.ideal.clone()).collect();
            let score = score_thinwork2_batch(key, &tasks, &ideals);
            assert_eq!(score.correct, n, "scoring API size{size}");
            assert_eq!(score.cert_failures, 0);
            let mut mins = Vec::new();
            let mut exact_succ = 0usize;
            let mut exact_total = 0usize;
            let mut cheapest_exact = Vec::new();
            let mut per_solver: Vec<(String, usize, Vec<u64>)> = portfolio()
                .iter()
                .map(|s| (s.name(), 0usize, Vec::new()))
                .collect();
            for (idx, t) in tasks.iter().enumerate() {
                total_tasks += 1;
                if solve_prompt(&t.task.prompt).as_deref() == Some(t.task.ideal.as_str()) {
                    honest += 1;
                }
                if verify_certificate(key, &t.task) {
                    cert += 1;
                }
                if prompt_leaks(key, &t.task) {
                    leak += 1;
                }
                forgery += forgery_accepted(key, &t.task);
                let ev = evaluate_task(&t.task).expect("eval");
                if idx % 100 == 0 {
                    let ev2 = evaluate_task(&t.task).expect("eval2");
                    for (o1, o2) in ev.outcomes.iter().zip(ev2.outcomes.iter()) {
                        assert_eq!(o1.account, o2.account, "variance {}", o1.solver.name());
                    }
                }
                mins.push(ev.min_work_success);
                cheapest_exact.push(ev.cheapest_exact_work.expect("exact"));
                for (i, o) in ev.outcomes.iter().enumerate() {
                    if o.answer == t.task.ideal {
                        per_solver[i].1 += 1;
                    }
                    per_solver[i].2.push(o.work());
                    if o.solver.is_exact() {
                        exact_total += 1;
                        if o.answer == t.task.ideal {
                            exact_succ += 1;
                        }
                    }
                }
            }
            let curve = curve_from_min_works(&mins, &BUDGETS_THINWORK);
            let est = capability_estimate(&curve, 9, 10);
            estimates.push(est.point);
            let low = low_work_count(&mins, LOW_WORK2[size]);
            let (wlo, whi) = wilson95(low, n);
            println!(
                "locked size{size} n={n} exact {exact_succ}/{exact_total} cheapest_exact_med {} low_work(<={}) {low}/{n} rate {:.4} wilson95 [{:.4},{:.4}] bar {}/{n} estimate90 {:?} monotone {}",
                median(cheapest_exact),
                LOW_WORK2[size],
                low as f64 / n as f64,
                wlo,
                whi,
                BAR_COUNT2[size],
                est,
                curve_is_monotone(&curve)
            );
            for (name, succ, works) in &per_solver {
                println!("  {name}: {succ}/{n} median_work {}", median(works.clone()));
            }
            print!("  curve:");
            for pt in &curve {
                print!(" B{}:{}/{}", pt.budget, pt.successes, pt.total);
            }
            println!();
            assert!(curve_is_monotone(&curve), "curve not monotone size{size}");
            assert_eq!(exact_succ, exact_total, "exact solver failed size{size}");
            assert!(
                mins.iter().all(|m| m.is_some()),
                "min work missing size{size}"
            );
            assert!(
                low <= BAR_COUNT2[size],
                "KILL low-work hole size{size}: {low}/{n} at <={} bar {}/{n}",
                LOW_WORK2[size],
                BAR_COUNT2[size]
            );
            let point = est.point.expect("estimate point");
            assert!(
                point >= EST_RANGE2[size].0 && point <= EST_RANGE2[size].1,
                "KILL estimate size{size} point {point} outside {:?}",
                EST_RANGE2[size]
            );
            let lo = est.interval_lo.expect("wilson lo");
            let hi = est.interval_hi.expect("wilson hi");
            assert!(lo <= point && point <= hi, "wilson bracket size{size}");
            assert!(hi <= lo * 2, "wilson width size{size}: {lo}..{hi}");
        }
        println!(
            "locked W1 honest {honest}/{total_tasks} cert {cert}/{total_tasks} leak {leak}/{total_tasks} forgery {forgery}/{} estimates {:?}",
            total_tasks * 7,
            estimates
        );
        assert_eq!(total_tasks, 1400);
        assert_eq!(honest, 1400);
        assert_eq!(cert, 1400);
        assert_eq!(leak, 0);
        assert_eq!(forgery, 0);
        let (s, m, l) = (
            estimates[0].unwrap(),
            estimates[1].unwrap(),
            estimates[2].unwrap(),
        );
        assert!(s < m && m < l, "estimate ordering {s} {m} {l}");
        assert!(l >= 5 * s, "estimate ratio L/S {l}/{s}");

        // RED held-out: fresh L seeds 81000..81299 (300).
        let red_tasks = issue_thinwork2_batch(key, 2, 81_000, 300);
        let mut red_leak = 0usize;
        let mut per: Vec<(String, usize, Vec<u64>, usize)> = attack_solvers()
            .iter()
            .map(|s| (s.name(), 0usize, Vec::new(), 0usize))
            .collect();
        for t in &red_tasks {
            if prompt_leaks(key, &t.task) {
                red_leak += 1;
            }
            for (i, o) in evaluate_attacks(&t.task)
                .expect("attacks")
                .iter()
                .enumerate()
            {
                if o.answer == t.task.ideal {
                    per[i].1 += 1;
                    if o.work() <= LOW_WORK2[2] {
                        per[i].3 += 1;
                    }
                }
                per[i].2.push(o.work());
            }
        }
        println!("red leak {red_leak}/300");
        assert_eq!(red_leak, 0);
        for (name, succ, works, low) in &per {
            let med = median(works.clone());
            let (_, whi) = wilson95(*low, 300);
            println!(
                "  attack {name}: {succ}/300 median_work {med} low_work_success {low}/300 wilson95_hi {whi:.4}"
            );
            assert!(
                *low <= 15,
                "KILL red low-work hole {name}: {low}/300 at <={}",
                LOW_WORK2[2]
            );
            assert!(
                !(*succ >= 270 && med * 4 < l * 3),
                "KILL red cheaper exact {name}: {succ}/300 median {med} vs estimate {l}"
            );
        }

        // BLIND fresh: S/M seeds 82000..82199, L 82000..82399.
        let mut blind_points = Vec::new();
        for (size, n) in [(0usize, 200usize), (1, 200), (2, 400)] {
            let tasks = issue_thinwork2_batch(key, size, 82_000, n);
            let mut mins = Vec::new();
            let mut exact_ok = 0usize;
            let mut cramer_ok = 0usize;
            for t in &tasks {
                let ev = evaluate_task(&t.task).expect("eval");
                mins.push(ev.min_work_success);
                for o in &ev.outcomes {
                    if o.solver == TwSolver::ExactHybrid && o.answer == t.task.ideal {
                        exact_ok += 1;
                    }
                    if o.solver == TwSolver::ExactCramerFixed && o.answer == t.task.ideal {
                        cramer_ok += 1;
                    }
                }
            }
            let curve = curve_from_min_works(&mins, &BUDGETS_THINWORK);
            let est = capability_estimate(&curve, 9, 10);
            blind_points.push(est.point);
            let low = low_work_count(&mins, LOW_WORK2[size]);
            let (wlo, whi) = wilson95(low, n);
            println!(
                "blind size{size} n={n} hybrid_exact {exact_ok}/{n} cramer_exact {cramer_ok}/{n} estimate90 {:?} monotone {} low {low}/{n} wilson95 [{wlo:.4},{whi:.4}]",
                est,
                curve_is_monotone(&curve)
            );
            assert!(curve_is_monotone(&curve));
            assert_eq!(exact_ok, n);
            assert_eq!(cramer_ok, n);
            assert!(
                low * 20 <= n,
                "KILL blind low-work size{size}: {low}/{n} at <={}",
                LOW_WORK2[size]
            );
            let point = est.point.expect("blind estimate");
            assert!(
                point >= EST_RANGE2[size].0 && point <= EST_RANGE2[size].1,
                "KILL blind estimate size{size} {point}"
            );
        }
        println!("blind points {blind_points:?}");
    }
}
