//! Randomized adversarial (property/fuzz) attack suite for
//! generator diversity, beside the formal proofs: the proofs
//! pin the abstract shape, this suite attacks the compiled
//! generator + diversity layer with seeded random parameters,
//! mutations, concentration/leakage attacks and degenerate
//! inputs. Every attack is deterministic (fixed seed stream),
//! so a failure reproduces exactly; counts are asserted, not
//! sampled-and-hoped.
//!
//! Attack criteria (each must hold for EVERY draw, not on
//! average):
//! 1. Privilege: any issued task is proven-unique by
//!    propagation, position fraction < 0.5, filled >= floor,
//!    ideal satisfies every rule, verdict exactly 1.
//! 2. No leak: the prompt carries neither task id nor seed.
//! 3. Determinism: same seed/options, identical fingerprints.
//! 4. Dedup/similarity: diverse batches contain no exact
//!    duplicate and no pair above the similarity ceiling.
//! 5. Accounting: attempted == issued + rejected + errors.
//! 6. Metric sanity under fuzz: entropy/HHI/similarity stay
//!    inside their mathematical bounds, similarity is
//!    symmetric with self-similarity 1, fingerprints are
//!    mutation-sensitive.
//! 7. Concentration attack detection: a batch of copies is
//!    reported as entropy 0 / HHI 1 / duplicate rate ~1.
//! 8. Held-out leakage attack detection: overlapping
//!    combinations are reported; hash partitions never leak;
//!    a batch generated with a held-out reservation contains
//!    no reserved combination.
//! 9. Degenerate fuzz: invalid families/contents/sizes/
//!    deviations and extreme sizes yield Err/None, never a
//!    panic and never an unproven issued task.

use engine_complexity::diversity::{
    diversity_report, exact_fingerprint, generate_diverse_batch, held_out_combo_report,
    is_held_out_combo, parameter_combo, partition_held_out, passes_privilege_gate, similarity,
    space_bounds, structural_fingerprint, DiverseBatchOptions, LOG10_ATOMS_OBSERVABLE_UNIVERSE,
    LOG10_GENEROUS_UNIVERSE_OPS,
};
use engine_core::blocks::Block;
use engine_generation::drawing::{
    generate_propagation_task, PropagationOptions, PROPAGATION_FAMILIES,
};
use engine_rules::rules::check_rules;
use engine_verify::verify::verify_drawing;
use std::collections::BTreeSet;

/// Deterministic fuzz stream (splitmix64), fixed seed.
struct Fuzz(u64);
impl Fuzz {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len() as u64) as usize]
    }
}

fn assert_privileges(task: &engine_core::program::Task, ctx: &str) {
    assert!(task.unique, "{ctx}: issued without uniqueness proof");
    assert_eq!(task.uniqueness_method, "propagation", "{ctx}");
    assert!(task.position_rule_fraction < 0.5, "{ctx}: position pinning");
    assert!(passes_privilege_gate(task), "{ctx}: privilege gate");
    assert!(
        check_rules(&task.rules, &task.ideal)
            .iter()
            .all(|r| r.satisfied),
        "{ctx}: ideal violates its own rules"
    );
    assert_eq!(verify_drawing(task, &task.ideal).verdict, 1.0, "{ctx}");
    assert!(
        !task.prompt.contains(&task.task_id),
        "{ctx}: prompt leaks task id"
    );
    // Seed leak check only when the seed string is long enough
    // not to occur by chance inside numbers in the prompt.
    if task.seed >= 100_000 {
        assert!(
            !task.prompt.contains(&task.seed.to_string()),
            "{ctx}: prompt leaks seed"
        );
    }
}

#[test]
fn fuzz_parameter_space_never_issues_unproven_or_panics() {
    let mut fuzz = Fuzz(0xD17E_2517);
    let families: Vec<Option<&str>> = PROPAGATION_FAMILIES
        .iter()
        .map(|f| Some(*f))
        .chain([None, Some("bogus"), Some(""), Some("SYMMETRY")])
        .collect();
    let contents: Vec<Option<&str>> = vec![
        Some("single"),
        Some("multi"),
        None,
        Some("triple"),
        Some(""),
    ];
    let sizes = [0usize, 1, 2, 3, 4, 5, 7, 9, 11, 13, 16, 21];
    let (mut issued, mut none, mut errors) = (0usize, 0usize, 0usize);
    let draws = 600;
    for draw in 0..draws {
        let opts = PropagationOptions {
            seed: Some(fuzz.next() & ((1u64 << 31) - 1)),
            width: Some(*fuzz.pick(&sizes)),
            height: Some(*fuzz.pick(&sizes)),
            family: fuzz.pick(&families).map(|s| s.to_string()),
            content: fuzz.pick(&contents).map(|s| s.to_string()),
            deviations: match fuzz.below(4) {
                0 => Some(fuzz.below(40) as i64),
                1 => Some(-(fuzz.below(5) as i64) - 1),
                _ => None,
            },
            max_attempts: 4,
            ..Default::default()
        };
        // A panic here fails the test: degenerate input must be
        // Err/None, and anything issued must carry privileges.
        match generate_propagation_task(&opts) {
            Ok(Some(task)) => {
                issued += 1;
                assert_privileges(&task, &format!("draw {draw} {opts:?}"));
            }
            Ok(None) => none += 1,
            Err(_) => errors += 1,
        }
    }
    assert_eq!(issued + none + errors, draws);
    assert!(issued > 50, "fuzz must actually issue tasks: {issued}");
    assert!(errors > 20, "fuzz must hit invalid space: {errors}");
    println!("fuzz params: draws={draws} issued={issued} none={none} errors={errors}");
}

#[test]
fn fuzz_diverse_batches_hold_all_criteria() {
    let mut fuzz = Fuzz(0xBA7C_11E5);
    let size_pool = [9usize, 11, 13, 15, 17, 21];
    let mut total_tasks = 0usize;
    for round in 0..8 {
        let n_sizes = 2 + fuzz.below(3) as usize;
        let mut sizes: Vec<usize> = (0..n_sizes).map(|_| *fuzz.pick(&size_pool)).collect();
        sizes.sort_unstable();
        sizes.dedup();
        let opts = DiverseBatchOptions {
            seed: fuzz.next(),
            count: 18,
            sizes,
            max_similarity: [0.85, 0.90, 0.95][fuzz.below(3) as usize],
            held_out_modulus: if round % 2 == 0 { Some(4) } else { None },
            held_out_residue: fuzz.below(4),
            ..Default::default()
        };
        let batch = generate_diverse_batch(&opts).unwrap();
        total_tasks += batch.tasks.len();
        assert!(
            batch.stats.accounting_ok(),
            "round {round}: {:?}",
            batch.stats
        );
        assert_eq!(batch.stats.issued, batch.tasks.len());
        assert_eq!(batch.report.duplicate_rate, 0.0, "round {round}");
        assert_eq!(batch.report.proven_unique_rate, 1.0, "round {round}");
        assert!(
            batch.report.max_pairwise_similarity <= opts.max_similarity + 1e-12,
            "round {round}: similarity ceiling breached"
        );
        for task in &batch.tasks {
            assert_privileges(task, &format!("round {round}"));
            if let Some(modulus) = opts.held_out_modulus {
                assert!(
                    !is_held_out_combo(&parameter_combo(task), modulus, opts.held_out_residue),
                    "round {round}: held-out combination issued"
                );
            }
        }
        // Determinism under the same options.
        let again = generate_diverse_batch(&opts).unwrap();
        let fp = |b: &engine_complexity::diversity::DiverseBatch| {
            b.tasks.iter().map(exact_fingerprint).collect::<Vec<_>>()
        };
        assert_eq!(fp(&batch), fp(&again), "round {round}: determinism");
    }
    println!("fuzz batches: rounds=8 tasks={total_tasks}");
}

#[test]
fn mutation_fuzz_fingerprints_and_similarity_are_sensitive() {
    let batch = generate_diverse_batch(&DiverseBatchOptions {
        seed: 7,
        count: 16,
        sizes: vec![9, 13],
        ..Default::default()
    })
    .unwrap();
    let mut fuzz = Fuzz(0x9A7A_7109);
    let mut mutations = 0usize;
    for task in &batch.tasks {
        // Self-similarity and symmetry on the unmutated task.
        assert_eq!(similarity(task, task).combined, 1.0);
        for _ in 0..40 {
            let mut mutant = task.clone();
            match fuzz.below(3) {
                0 => {
                    // Flip one filled cell's colour.
                    let filled: Vec<(usize, usize)> = mutant
                        .ideal
                        .filled_cells()
                        .iter()
                        .map(|b| (b.x, b.y))
                        .collect();
                    let (x, y) = *fuzz.pick(&filled);
                    let old = mutant.ideal.cells[y][x].take().unwrap();
                    let new_color = if old.color == "red" { "blue" } else { "red" };
                    mutant.ideal.cells[y][x] =
                        Some(Block::new(x, y, new_color, old.symbol.clone()));
                }
                1 => {
                    // Remove one filled cell (keep at least one).
                    if mutant.ideal.n_filled() > 1 {
                        let filled: Vec<(usize, usize)> = mutant
                            .ideal
                            .filled_cells()
                            .iter()
                            .map(|b| (b.x, b.y))
                            .collect();
                        let (x, y) = *fuzz.pick(&filled);
                        mutant.ideal.cells[y][x] = None;
                    }
                }
                _ => {
                    // Drop one rule (keep at least one).
                    if mutant.rules.len() > 1 {
                        let idx = fuzz.below(mutant.rules.len() as u64) as usize;
                        mutant.rules.remove(idx);
                    }
                }
            }
            mutations += 1;
            assert_ne!(
                exact_fingerprint(task),
                exact_fingerprint(&mutant),
                "mutation invisible to exact fingerprint"
            );
            let sim = similarity(task, &mutant);
            assert!(sim.combined < 1.0, "mutation invisible to similarity");
            assert!((0.0..=1.0).contains(&sim.combined));
            assert_eq!(sim.combined, similarity(&mutant, task).combined);
            let _ = structural_fingerprint(&mutant); // never panics
        }
    }
    assert_eq!(mutations, 16 * 40);
    println!("mutation fuzz: mutations={mutations}");
}

#[test]
fn concentration_attack_is_detected_not_hidden() {
    let task = generate_propagation_task(&PropagationOptions {
        seed: Some(123),
        ..Default::default()
    })
    .unwrap()
    .unwrap();
    let copies: Vec<_> = (0..50).map(|_| task.clone()).collect();
    let report = diversity_report(&copies);
    assert_eq!(report.n_unique_exact, 1);
    assert!((report.duplicate_rate - 49.0 / 50.0).abs() < 1e-12);
    assert_eq!(report.family.entropy_bits, 0.0);
    assert_eq!(report.family.hhi, 1.0);
    assert_eq!(report.family.max_share, 1.0);
    assert_eq!(report.max_pairwise_similarity, 1.0);
    assert_eq!(report.frac_pairs_over_0_9, 1.0);
}

#[test]
fn held_out_leakage_attack_is_detected_and_partition_never_leaks() {
    let batch = generate_diverse_batch(&DiverseBatchOptions {
        seed: 99,
        count: 30,
        sizes: vec![9, 13, 17],
        ..Default::default()
    })
    .unwrap();
    // Attack: pretend the issued set is also held out.
    let leaked = held_out_combo_report(&batch.tasks, &batch.tasks);
    assert!(!leaked.disjoint());
    assert_eq!(leaked.leakage_rate, 1.0);
    // Defence: hash partition is disjoint for every modulus.
    for modulus in 2..=9u64 {
        for residue in 0..modulus {
            let (issued, held) = partition_held_out(&batch.tasks, modulus, residue);
            assert_eq!(issued.len() + held.len(), batch.tasks.len());
            let report = held_out_combo_report(&issued, &held);
            assert!(
                report.disjoint(),
                "modulus {modulus} residue {residue} leaked {:?}",
                report.overlapping_combos
            );
            assert_eq!(report.leakage_rate, 0.0);
        }
    }
}

#[test]
fn metric_bounds_hold_under_random_batches() {
    let mut fuzz = Fuzz(0x03E7_A1C5);
    for _round in 0..6 {
        let mut tasks = Vec::new();
        for _ in 0..30 {
            let opts = PropagationOptions {
                seed: Some(fuzz.next() & ((1u64 << 31) - 1)),
                width: Some(*fuzz.pick(&[9usize, 13, 17])),
                height: Some(*fuzz.pick(&[9usize, 13, 17])),
                family: Some(fuzz.pick(&PROPAGATION_FAMILIES).to_string()),
                ..Default::default()
            };
            if let Ok(Some(task)) = generate_propagation_task(&opts) {
                tasks.push(task);
            }
        }
        let report = diversity_report(&tasks);
        for dist in [
            &report.family,
            &report.shape,
            &report.size,
            &report.rule_kind_occurrence,
            &report.color_cells,
            &report.symbol_cells,
            &report.combo,
        ] {
            let k = dist.observed();
            assert!(dist.entropy_bits >= 0.0);
            if k > 0 {
                assert!(dist.entropy_bits <= (k as f64).log2() + 1e-9);
                assert!(dist.hhi >= 1.0 / k as f64 - 1e-12 && dist.hhi <= 1.0 + 1e-12);
                assert!(dist.effective_categories <= k as f64 + 1e-9);
                assert!((0.0..=1.0).contains(&dist.max_share));
            }
            if let Some(cov) = dist.coverage {
                assert!((0.0..=1.0).contains(&cov));
            }
        }
        assert!((0.0..=1.0).contains(&report.duplicate_rate));
        assert!((0.0..=1.0).contains(&report.mean_pairwise_similarity));
        let unique: BTreeSet<String> = tasks.iter().map(exact_fingerprint).collect();
        assert_eq!(report.n_unique_exact, unique.len());
    }
}

#[test]
fn space_bounds_fuzz_monotonic_and_finite() {
    let mut fuzz = Fuzz(0x000B_04D5);
    for _ in 0..2000 {
        let (w, h) = (fuzz.below(64) as usize, fuzz.below(64) as usize);
        let (c, s) = (fuzz.below(9) as usize, fuzz.below(9) as usize);
        let b = space_bounds(w, h, c, s);
        assert!(b.log10_candidate_drawings.is_finite() && b.log10_candidate_drawings >= 0.0);
        // Growing any dimension never shrinks the space.
        assert!(
            space_bounds(w + 1, h, c, s).log10_candidate_drawings >= b.log10_candidate_drawings
        );
        assert!(
            space_bounds(w, h, c + 1, s).log10_candidate_drawings >= b.log10_candidate_drawings
        );
        // Margin arithmetic is exact, budgets ordered.
        assert!(
            (b.margin_over_atoms - (b.log10_candidate_drawings - LOG10_ATOMS_OBSERVABLE_UNIVERSE))
                .abs()
                < 1e-9
        );
        assert!(b.margin_over_atoms > b.margin_over_universe_ops);
        assert_eq!(
            b.enumeration_exceeds(LOG10_GENEROUS_UNIVERSE_OPS),
            b.margin_over_universe_ops > 0.0
        );
    }
    println!("space-bounds fuzz: draws=2000");
}
