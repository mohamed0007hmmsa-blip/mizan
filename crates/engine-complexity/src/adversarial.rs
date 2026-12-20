//! Randomised adversarial algorithm test suite (Mohamed's
//! criterion, 2026-12-18): property/fuzz attacks BESIDE formal
//! proof, never instead of it.
//!
//! Each criterion carries an explicit proof-level label:
//! Lean-abstract theorems are about the model; exhaustive /
//! propagation certificates confirm tasks; independent small-case
//! exhaustion, seeded fuzz, mutation and domain-extension
//! attacks are empirical evidence bounded by seed and budget;
//! stereotypy/thinking-cost numbers are diagnostics. A green
//! suite means "no counterexample found within these budgets",
//! and the report says exactly that -- it never upgrades a task
//! or a claim.
//!
//! Criteria:
//! 1. independent semantics + uniqueness fuzz (second
//!    implementation, full-domain brute force, edge-biased rules);
//! 2. generated small tasks audited exhaustively against the
//!    independent semantics;
//! 3. prompt AST correspondence on every battery task;
//! 4. prompt mutation attack (no silent parser acceptance);
//! 5. domain-extension attack: a novel symbol (unconstrained
//!    mode) must not create a second rule-satisfying drawing;
//! 6. one-cell mutant attack: every one-cell mutant of a unique
//!    task's ideal must violate the rules (independent semantics);
//! 7. stereotypy/distribution metrics with resource-impossibility
//!    and thinking-cost proxies (diagnostic only).

use engine_audit::stereotypy::{log10_state_space, measure_stereotypy, StereotypyReport};
use engine_core::blocks::{Block, Drawing};
use engine_core::program::Task;
use engine_generation::drawing::{generate_tasks, GenerateOptions};
use engine_text::prompt_ast::{check_correspondence, mutate_prompt_attack};
use engine_uniqueness::independent::{
    audit_small, fuzz_audit, spec_satisfies_all, FuzzReport, ProofLevel,
};

/// One attack criterion with its evidence level.
#[derive(Clone, Debug)]
pub struct Criterion {
    /// Criterion name.
    pub name: String,
    /// Evidence level label (see module docs).
    pub proof_level: ProofLevel,
    /// Passed within its stated budget.
    pub passed: bool,
    /// Human-readable detail with denominators.
    pub detail: String,
}

/// Suite configuration. Budgets are explicit so a pass is always
/// read with its bounds.
#[derive(Clone, Debug)]
pub struct AdversarialConfig {
    /// Master seed (reproduces fuzz + mutations).
    pub seed: u64,
    /// Independent fuzz cases.
    pub fuzz_cases: usize,
    /// Prompt mutations per battery task (first task only when
    /// the battery is large; see runner).
    pub prompt_mutations: usize,
    /// Max full-domain states for exhaustive audit of one
    /// generated task; larger tasks are skipped and counted.
    pub max_audit_states: u64,
}

impl Default for AdversarialConfig {
    fn default() -> Self {
        AdversarialConfig {
            seed: 0x5EED,
            fuzz_cases: 44,
            prompt_mutations: 400,
            max_audit_states: 60_000,
        }
    }
}

/// Suite report.
#[derive(Clone, Debug)]
pub struct AdversarialReport {
    /// Per-criterion verdicts with proof levels.
    pub criteria: Vec<Criterion>,
    /// Independent fuzz report.
    pub fuzz: FuzzReport,
    /// Stereotypy metrics over the battery.
    pub stereotypy: StereotypyReport,
    /// Battery size.
    pub battery_tasks: usize,
    /// Battery tasks exhaustively audited.
    pub audited_tasks: usize,
    /// Battery tasks skipped by the state budget (resource bound,
    /// counted -- never silently dropped).
    pub skipped_tasks: usize,
}

impl AdversarialReport {
    /// All criteria passed within their budgets. Empirical
    /// statement, not a proof. An empty criterion list is no
    /// evidence and never passes (2026-12-20 audit: an empty
    /// battery passed 6 of 6 criteria vacuously).
    pub fn passed(&self) -> bool {
        !self.criteria.is_empty() && self.criteria.iter().all(|c| c.passed)
    }

    /// JSON rendering (stable keys).
    pub fn to_json(&self) -> String {
        let criteria: Vec<String> = self
            .criteria
            .iter()
            .map(|c| {
                format!(
                    "{{\"name\": {}, \"proof_level\": {}, \"passed\": {}, \"detail\": {}}}",
                    engine_core::json_str(&c.name),
                    engine_core::json_str(c.proof_level.label()),
                    c.passed,
                    engine_core::json_str(&c.detail)
                )
            })
            .collect();
        format!(
            "{{\"passed\": {}, \"battery_tasks\": {}, \"audited_tasks\": {}, \
             \"skipped_tasks\": {}, \"criteria\": [{}], \"fuzz\": {}, \
             \"stereotypy\": {}}}",
            self.passed(),
            self.battery_tasks,
            self.audited_tasks,
            self.skipped_tasks,
            criteria.join(", "),
            self.fuzz.to_json(),
            self.stereotypy.to_json()
        )
    }
}

/// Generate a small battery the independent auditor can exhaust:
/// 3x2 grids over 2 colours x 2 symbols (5^6 = 15625 drawings),
/// constrained mode so the stated alphabet is the scored domain.
pub fn small_battery(seed: u64, n: usize) -> Result<Vec<Task>, String> {
    battery_with_mode(seed, n, "constrained")
}

/// Same battery in unconstrained mode. The palette grows by
/// A-D, so exhaustive audit is budget-skipped, but the
/// domain-extension (novel symbol) attack still applies.
/// Generation now proves uniqueness over the expanded domain
/// (palette + mentioned symbols + one fresh representative;
/// see `engine_uniqueness::uniqueness::enforce_uniqueness_expanded`),
/// so a unique-labelled unconstrained task must survive the
/// novel-symbol attack -- the 2026-12-18 counterexample that
/// motivated the fix is kept as a regression test below.
pub fn unconstrained_battery(seed: u64, n: usize) -> Result<Vec<Task>, String> {
    battery_with_mode(seed, n, "unconstrained")
}

fn battery_with_mode(seed: u64, n: usize, mode: &str) -> Result<Vec<Task>, String> {
    let opts = GenerateOptions {
        width: Some(3),
        height: Some(2),
        symbol_mode: Some(mode.to_string()),
        colors: Some(vec!["red".into(), "blue".into()]),
        symbols: Some(vec!["*".into(), "#".into()]),
        ..Default::default()
    };
    generate_tasks(n as i64, Some(seed), &opts)
}

fn domain_states(task: &Task) -> f64 {
    10f64.powf(log10_state_space(task))
}

/// One-cell mutants of the ideal within the task palette, plus
/// novel-symbol mutants in unconstrained mode. For a unique task
/// every mutant must violate the rules under the independent
/// semantics; a satisfying mutant is a second solution (or, for
/// the novel symbol, a prompt-domain counterexample).
fn mutant_attack(task: &Task) -> (usize, Vec<String>) {
    let mut checked = 0usize;
    let mut counterexamples = Vec::new();
    let novel = "\u{00a7}"; // section sign: writable, in no palette
    let mut symbols = task.allowed_symbols.clone();
    if task.symbol_mode == "unconstrained" && !symbols.iter().any(|s| s == novel) {
        symbols.push(novel.to_string());
    }
    for y in 0..task.height {
        for x in 0..task.width {
            let mut variants: Vec<Option<(String, String)>> = vec![None];
            for color in &task.allowed_colors {
                for symbol in &symbols {
                    variants.push(Some((color.clone(), symbol.clone())));
                }
            }
            for variant in variants {
                let current = task
                    .ideal
                    .at(x, y)
                    .map(|b| (b.color.clone(), b.symbol.clone()));
                if variant == current {
                    continue;
                }
                let mut blocks: Vec<Block> = task
                    .ideal
                    .filled_cells()
                    .iter()
                    .filter(|b| (b.x, b.y) != (x, y))
                    .map(|b| (*b).clone())
                    .collect();
                if let Some((color, symbol)) = &variant {
                    blocks.push(Block::new(x, y, color.clone(), symbol.clone()));
                }
                let mutant = Drawing::from_cells(task.width, task.height, blocks);
                checked += 1;
                match spec_satisfies_all(&task.rules, &mutant) {
                    Ok(true) => {
                        counterexamples.push(format!(
                            "task {}: one-cell mutant at ({x},{y}) -> {variant:?} \
                         satisfies all rules but differs from the ideal",
                            task.task_id
                        ));
                    }
                    Ok(false) => {}
                    // A spec error was previously swallowed as
                    // "does not satisfy" (unwrap_or(false)), so a
                    // corrupt rule escaped the attack entirely.
                    Err(e) => counterexamples.push(format!(
                        "task {}: spec error on mutant at ({x},{y}): {e}",
                        task.task_id
                    )),
                }
            }
        }
    }
    // Whole-symbol novel swap (orbit-style): replace every cell
    // holding one symbol with the novel symbol at once. Symmetry /
    // tiling partners move together, so this reaches second
    // solutions one-cell mutants cannot.
    if task.symbol_mode == "unconstrained" {
        for symbol in &task.allowed_symbols {
            let blocks: Vec<Block> = task
                .ideal
                .filled_cells()
                .iter()
                .map(|b| {
                    if &b.symbol == symbol {
                        Block::new(b.x, b.y, b.color.clone(), novel)
                    } else {
                        (*b).clone()
                    }
                })
                .collect();
            if blocks.iter().any(|b| b.symbol == novel) {
                let mutant = Drawing::from_cells(task.width, task.height, blocks);
                checked += 1;
                if mutant != task.ideal && spec_satisfies_all(&task.rules, &mutant).unwrap_or(false)
                {
                    counterexamples.push(format!(
                        "task {}: novel-symbol swap of {symbol:?} satisfies \
                         all rules (unconstrained domain extension)",
                        task.task_id
                    ));
                }
            }
        }
    }
    (checked, counterexamples)
}

/// Structural corruption check run before any downstream
/// auditor touches a task (2026-12-20 audit: a task whose
/// rule kind was mutated to an unknown kind, or whose stated
/// dimensions disagreed with its ideal drawing, panicked the
/// whole suite inside downstream code). Corrupt tasks are
/// counted and fail the criteria they would have fed; they
/// are never silently dropped and never crash the run.
fn task_corruption(task: &Task) -> Option<String> {
    if task.width != task.ideal.width || task.height != task.ideal.height {
        return Some(format!(
            "task {}: stated {}x{} but ideal is {}x{}",
            task.task_id, task.width, task.height, task.ideal.width, task.ideal.height
        ));
    }
    if task.ideal.cells.len() != task.height
        || task.ideal.cells.iter().any(|row| row.len() != task.width)
    {
        return Some(format!("task {}: ideal cell grid is ragged", task.task_id));
    }
    if task.allowed_colors.is_empty() || task.allowed_symbols.is_empty() {
        return Some(format!(
            "task {}: empty colour/symbol palette",
            task.task_id
        ));
    }
    if let Err(e) = spec_satisfies_all(&task.rules, &task.ideal) {
        return Some(format!("task {}: spec error: {e}", task.task_id));
    }
    None
}

/// Run the suite over a battery. The battery is supplied by the
/// caller (generated or imported); the suite never chooses its
/// own exam beyond the seeded fuzz cases.
pub fn run_adversarial_suite(tasks: &[Task], config: &AdversarialConfig) -> AdversarialReport {
    let mut criteria = Vec::new();
    let corrupt: Vec<String> = tasks.iter().filter_map(task_corruption).collect();
    let sound: Vec<&Task> = tasks
        .iter()
        .filter(|t| task_corruption(t).is_none())
        .collect();
    let corrupt_note = if corrupt.is_empty() {
        String::new()
    } else {
        format!(
            "; {} corrupt task(s) excluded and failed: {}",
            corrupt.len(),
            corrupt[..corrupt.len().min(3)].join(" | ")
        )
    };

    // 1. Independent fuzz.
    let fuzz = fuzz_audit(config.seed, config.fuzz_cases);
    criteria.push(Criterion {
        name: "independent-semantics-uniqueness-fuzz".to_string(),
        proof_level: ProofLevel::PropertyFuzzEmpirical,
        passed: config.fuzz_cases > 0 && fuzz.passed(),
        detail: format!(
            "{} cases, {} drawings examined, {} exhausted, \
             {} brute-unique, {} zero-solution, {} collapse, \
             {} propagation-proven, {} mismatches (seed {})",
            fuzz.cases,
            fuzz.states_examined,
            fuzz.exhausted_cases,
            fuzz.unique_cases,
            fuzz.zero_solution_cases,
            fuzz.collapse_cases,
            fuzz.propagation_proven_cases,
            fuzz.mismatches.len(),
            fuzz.seed
        ),
    });

    // 2. Exhaustive independent audit of battery tasks within budget.
    let (mut audited, mut skipped) = (0usize, 0usize);
    let mut audit_mismatches: Vec<String> = Vec::new();
    for task in &sound {
        if domain_states(task) > config.max_audit_states as f64 {
            skipped += 1;
            continue;
        }
        audited += 1;
        let report = audit_small(
            &task.rules,
            &task.ideal,
            &task.allowed_colors,
            &task.allowed_symbols,
            config.max_audit_states,
        );
        for mismatch in report.mismatches {
            audit_mismatches.push(format!("task {}: {mismatch}", task.task_id));
        }
        if task.unique && report.brute_count_capped != 1 {
            audit_mismatches.push(format!(
                "task {}: claimed unique ({}) but brute count capped at {}",
                task.task_id, task.uniqueness_method, report.brute_count_capped
            ));
        }
    }
    criteria.push(Criterion {
        name: "generated-tasks-independent-exhaustive".to_string(),
        proof_level: ProofLevel::IndependentExhaustiveSmall,
        passed: audit_mismatches.is_empty() && audited > 0 && corrupt.is_empty(),
        detail: format!(
            "{audited} of {} tasks exhausted within {} states, \
             {skipped} skipped by budget, {} mismatches{}{corrupt_note}",
            tasks.len(),
            config.max_audit_states,
            audit_mismatches.len(),
            if audit_mismatches.is_empty() {
                String::new()
            } else {
                format!(
                    ": {}",
                    audit_mismatches[..audit_mismatches.len().min(3)].join(" | ")
                )
            }
        ),
    });

    // 3. Prompt correspondence on every task.
    let mut correspondence_failures = 0usize;
    let mut gap_labels: Vec<String> = Vec::new();
    for task in &sound {
        let report = check_correspondence(task);
        if !report.passed() {
            correspondence_failures += 1;
        }
        for gap in report.gaps {
            let label = gap.label().to_string();
            if !gap_labels.contains(&label) {
                gap_labels.push(label);
            }
        }
    }
    criteria.push(Criterion {
        name: "prompt-ast-correspondence".to_string(),
        proof_level: ProofLevel::IndependentExhaustiveSmall,
        passed: correspondence_failures == 0 && !sound.is_empty() && corrupt.is_empty(),
        detail: format!(
            "{} of {} prompts parse to the task AST and render back \
             byte-for-byte; labelled semantic gaps present: [{}]{corrupt_note}",
            sound.len() - correspondence_failures,
            tasks.len(),
            gap_labels.join(", ")
        ),
    });

    // 4. Prompt mutation attack on the first task (mutations are
    // per-prompt; one representative prompt per run, seed varies).
    let (mutation_passed, mutation_detail) = match sound.first() {
        Some(task) if config.prompt_mutations > 0 => {
            let report = mutate_prompt_attack(task, config.seed, config.prompt_mutations);
            (
                report.passed(),
                format!(
                    "{} mutations of task {} prompt: {} rejected, {} \
                     canonical-other, {} silent acceptances",
                    report.cases,
                    task.task_id,
                    report.rejected,
                    report.canonical_other,
                    report.silent_acceptances.len()
                ),
            )
        }
        _ => (
            false,
            format!(
                "no prompt mutated ({} sound task(s), {} mutations configured){corrupt_note}",
                sound.len(),
                config.prompt_mutations
            ),
        ),
    };
    criteria.push(Criterion {
        name: "prompt-mutation-attack".to_string(),
        proof_level: ProofLevel::PropertyFuzzEmpirical,
        passed: mutation_passed,
        detail: mutation_detail,
    });

    // 5+6. Mutant / domain-extension attack on unique tasks.
    let (mut mutants_checked, mut counterexamples) = (0usize, Vec::new());
    let mut unique_tasks = 0usize;
    for task in sound.iter().filter(|t| t.unique) {
        unique_tasks += 1;
        let (checked, found) = mutant_attack(task);
        mutants_checked += checked;
        counterexamples.extend(found);
    }
    criteria.push(Criterion {
        name: "one-cell-mutant-and-domain-extension".to_string(),
        proof_level: ProofLevel::IndependentExhaustiveSmall,
        passed: counterexamples.is_empty() && unique_tasks > 0 && corrupt.is_empty(),
        detail: format!(
            "{mutants_checked} mutants over {unique_tasks} unique tasks \
             (incl. novel-symbol extension in unconstrained mode), \
             {} counterexamples{}{corrupt_note}",
            counterexamples.len(),
            if counterexamples.is_empty() {
                String::new()
            } else {
                format!(
                    ": {}",
                    counterexamples[..counterexamples.len().min(3)].join(" | ")
                )
            }
        ),
    });

    // 7. Stereotypy / resource / thinking-cost diagnostics.
    let sound_owned: Vec<Task> = sound.iter().map(|t| (*t).clone()).collect();
    let stereotypy = measure_stereotypy(&sound_owned);
    // Empty-evidence rule for this direct-field consumer
    // (2026-12-20): read the *_opt accessors, never the raw
    // f64 fields. No data renders `no_data`, never bare NaN,
    // and only a measured duplicate rate of exactly 0 over
    // at least 2 sound tasks passes -- absence is not a
    // measured zero (the old `rate == 0.0` already failed on
    // NaN, but only implicitly).
    let fmt_opt = |value: Option<f64>, prec: usize| match value {
        Some(v) => format!("{v:.prec$}"),
        None => "no_data".to_string(),
    };
    criteria.push(Criterion {
        name: "stereotypy-distribution-diagnostics".to_string(),
        proof_level: ProofLevel::DiagnosticMetric,
        // Diagnostics do not pass/fail a proof; the criterion is
        // that the metrics were computed with denominators and
        // flags surfaced. Duplicate prompts are the one hard
        // stereotypy failure.
        passed: stereotypy.duplicate_prompt_rate_opt() == Some(0.0)
            && sound.len() >= 2
            && corrupt.is_empty(),
        detail: format!(
            "n={}{}, distinct prompts {}, shape max share {}, \
             rule-kind coverage {}, mean log10 state space {} \
             (max {}), exhaustive-feasible {}, flags: [{}]{}",
            stereotypy.n_tasks,
            if stereotypy.no_data { " no_data" } else { "" },
            fmt_opt(stereotypy.distinct_prompt_fraction_opt(), 2),
            fmt_opt(stereotypy.shape.max_share_opt(), 2),
            fmt_opt(stereotypy.rule_kind_coverage_opt(), 2),
            fmt_opt(stereotypy.mean_log10_state_space_opt(), 1),
            fmt_opt(stereotypy.max_log10_state_space_opt(), 1),
            fmt_opt(stereotypy.exhaustive_feasible_fraction_opt(), 2),
            stereotypy.flags.join(" | "),
            corrupt_note
        ),
    });

    AdversarialReport {
        criteria,
        fuzz,
        stereotypy,
        battery_tasks: tasks.len(),
        audited_tasks: audited,
        skipped_tasks: skipped,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn suite_passes_on_small_generated_battery() {
        let tasks = small_battery(7, 4).unwrap();
        assert_eq!(tasks.len(), 4);
        let config = AdversarialConfig {
            seed: 99,
            fuzz_cases: 22,
            prompt_mutations: 200,
            max_audit_states: 60_000,
        };
        let report = run_adversarial_suite(&tasks, &config);
        for criterion in &report.criteria {
            assert!(
                criterion.passed,
                "{} [{}]: {}",
                criterion.name,
                criterion.proof_level.label(),
                criterion.detail
            );
        }
        assert!(report.passed());
        assert_eq!(report.audited_tasks, 4);
        assert!(report.to_json().contains("property-fuzz-empirical"));
    }

    #[test]
    fn domain_extension_no_longer_refutes_unconstrained_unique_claim() {
        // Regression witness (seed 7): before the expanded-domain
        // fix, a unique-labelled unconstrained task's ideal
        // symbol could be swapped for a novel symbol while
        // satisfying every rule (uniqueness was proven over the
        // finite palette while prompt/scorer allow any symbol).
        // Generation now proves uniqueness over palette +
        // mentioned + one fresh representative, so the attack
        // must find no counterexample among unique tasks. The
        // attack itself is unchanged and still catches a
        // hand-built false-unique task (next test).
        let tasks = unconstrained_battery(7, 4).unwrap();
        assert!(
            tasks.iter().any(|t| t.unique),
            "battery must contain a unique task for the attack to bite"
        );
        let config = AdversarialConfig {
            fuzz_cases: 0,
            prompt_mutations: 10,
            ..Default::default()
        };
        let report = run_adversarial_suite(&tasks, &config);
        let criterion = report
            .criteria
            .iter()
            .find(|c| c.name.contains("domain-extension"))
            .unwrap();
        assert!(criterion.passed, "{}", criterion.detail);
        assert!(
            criterion.detail.contains("0 counterexamples"),
            "{}",
            criterion.detail
        );
    }

    #[test]
    fn mutant_attack_catches_false_unique() {
        // A task falsely claimed unique: count==1 on a 2x1 grid
        // has many solutions; one-cell mutants must expose it.
        let ideal = Drawing::from_cells(2, 1, [Block::new(0, 0, "red", "*")]);
        let mut task = Task::new(
            "false-unique",
            1,
            2,
            1,
            "line",
            "constrained",
            vec!["*".into(), "#".into()],
            vec!["red".into(), "blue".into()],
            vec![engine_core::program::Rule::from_pairs(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "1"),
                    ("op", "=="),
                ],
            )],
            ideal,
        );
        task.unique = true;
        task.uniqueness_method = "exhaustive".into();
        task.prompt = engine_text::textgen::prompt(&task);
        let config = AdversarialConfig {
            fuzz_cases: 0,
            prompt_mutations: 10,
            ..Default::default()
        };
        let report = run_adversarial_suite(&[task], &config);
        assert!(!report.passed());
        assert!(report
            .criteria
            .iter()
            .any(|c| c.name.contains("mutant") && !c.passed));
    }
    #[test]
    fn empty_battery_and_empty_criteria_never_pass() {
        // 2026-12-20 audit: empty battery passed 6 of 6
        // criteria vacuously; empty criterion list passed too.
        let config = AdversarialConfig {
            seed: 1,
            fuzz_cases: 0,
            prompt_mutations: 10,
            max_audit_states: 60_000,
        };
        let report = run_adversarial_suite(&[], &config);
        assert!(!report.passed());
        assert_eq!(report.criteria.len(), 6);
        assert!(report.criteria.iter().all(|c| !c.passed));
        let empty = AdversarialReport {
            criteria: Vec::new(),
            fuzz: report.fuzz.clone(),
            stereotypy: report.stereotypy.clone(),
            battery_tasks: 0,
            audited_tasks: 0,
            skipped_tasks: 0,
        };
        assert!(!empty.passed());
        // Zero fuzz cases / zero mutations are no evidence even
        // on a real battery.
        let tasks = small_battery(7, 4).unwrap();
        let report = run_adversarial_suite(&tasks, &config);
        let fuzz_criterion = &report.criteria[0];
        assert!(!fuzz_criterion.passed, "{}", fuzz_criterion.detail);
    }

    #[test]
    fn stereotypy_criterion_empty_detail_is_no_data_not_nan_or_pass() {
        // Direct-field consumer audit (2026-12-20): the pass
        // logic already failed on empty (NaN == 0.0 is false),
        // but the detail printed six bare NaN values.
        let config = AdversarialConfig {
            seed: 1,
            fuzz_cases: 0,
            prompt_mutations: 10,
            max_audit_states: 60_000,
        };
        let report = run_adversarial_suite(&[], &config);
        let criterion = report
            .criteria
            .iter()
            .find(|c| c.name == "stereotypy-distribution-diagnostics")
            .unwrap();
        assert!(!criterion.passed, "{}", criterion.detail);
        assert!(criterion.detail.contains("no_data"), "{}", criterion.detail);
        assert!(!criterion.detail.contains("NaN"), "{}", criterion.detail);
        let json = report.to_json();
        assert!(!json.contains("NaN"), "{json}");
        assert!(json.contains("\"no_data\": true"), "{json}");
        // One task: duplicate rate is a measured 0, but the
        // criterion still must not pass (denominator < 2) and
        // the detail must show measured numbers, not no_data.
        let one = small_battery(7, 1).unwrap();
        let report = run_adversarial_suite(&one, &config);
        let criterion = report
            .criteria
            .iter()
            .find(|c| c.name == "stereotypy-distribution-diagnostics")
            .unwrap();
        assert!(!criterion.passed, "{}", criterion.detail);
        assert_eq!(report.stereotypy.duplicate_prompt_rate_opt(), Some(0.0));
        assert!(!criterion.detail.contains("NaN"), "{}", criterion.detail);
        assert!(
            !criterion.detail.contains("no_data"),
            "{}",
            criterion.detail
        );
    }

    #[test]
    fn corrupt_tasks_fail_criteria_without_panicking() {
        // Unknown rule kind and stated/ideal dimension
        // mismatch both panicked the suite before the fix.
        let config = AdversarialConfig {
            seed: 1,
            fuzz_cases: 0,
            prompt_mutations: 10,
            max_audit_states: 60_000,
        };
        let make = |id: &str| {
            let ideal = Drawing::from_cells(2, 1, [Block::new(0, 0, "red", "*")]);
            let mut task = Task::new(
                id,
                1,
                2,
                1,
                "line",
                "constrained",
                vec!["*".into()],
                vec!["red".into()],
                vec![engine_core::program::Rule::from_pairs(
                    "count",
                    &[
                        ("target", "color"),
                        ("value", "red"),
                        ("n", "1"),
                        ("op", "=="),
                    ],
                )],
                ideal,
            );
            task.unique = true;
            task.prompt = engine_text::textgen::prompt(&task);
            task
        };
        let mut bogus_rule = make("bogus-rule");
        bogus_rule.rules[0].kind = "bogus_kind".into();
        let mut bad_dims = make("bad-dims");
        bad_dims.width = 5;
        bad_dims.height = 5;
        for task in [bogus_rule, bad_dims] {
            let report = run_adversarial_suite(&[task], &config);
            assert!(!report.passed());
            assert!(
                report
                    .criteria
                    .iter()
                    .any(|c| c.detail.contains("corrupt task")),
                "{:?}",
                report
                    .criteria
                    .iter()
                    .map(|c| &c.detail)
                    .collect::<Vec<_>>()
            );
        }
    }

    #[test]
    fn battery_prompts_carry_no_task_seed_and_fingerprint_holds() {
        // Model-facing prompts: no TASK/SEED/task_id (the suite
        // report naming task ids/seeds is operator-facing, not
        // a prompt). Fingerprint recorded before the fix.
        fn fnv(s: &str, h: &mut u64) {
            for b in s.bytes() {
                *h ^= b as u64;
                *h = h.wrapping_mul(0x100000001b3);
            }
            *h ^= 0xff;
            *h = h.wrapping_mul(0x100000001b3);
        }
        let mut h: u64 = 0xcbf29ce484222325;
        for task in small_battery(7, 4).unwrap() {
            assert!(!task.prompt.contains("TASK "));
            assert!(!task.prompt.contains("SEED "));
            assert!(!task.prompt.contains(&task.task_id));
            // Strip the answer-format sentence appended
            // 2026-12-20 (prompt/scorer audit): wording, not
            // task identity; the pin proves spec/id unchanged.
            let spec = task
                .prompt
                .strip_suffix(&format!(
                    " {}",
                    engine_text::textgen::answer_format_sentence(task.width, task.height)
                ))
                .unwrap_or(&task.prompt);
            fnv(spec, &mut h);
            fnv(&task.task_id, &mut h);
        }
        assert_eq!(h, 0x2a303229f3357e21);
    }
}
