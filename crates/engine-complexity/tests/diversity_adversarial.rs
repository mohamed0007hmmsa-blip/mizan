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
//!    panic and never an unproven issued task; an empty
//!    batch is explicit `no_data` (NaN rates), and a
//!    singleton's uncompared similarity is `no_data` too.

use engine_complexity::diversity::{
    diversity_report, exact_fingerprint, generate_diverse_batch, held_out_combo_report, herfindahl,
    is_held_out_combo, parameter_combo, partition_held_out, passes_privilege_gate,
    shannon_entropy_bits, similarity, space_bounds, structural_fingerprint, DiverseBatchOptions,
    GenerationStats, LOG10_ATOMS_OBSERVABLE_UNIVERSE, LOG10_GENEROUS_UNIVERSE_OPS,
};
use engine_core::blocks::Block;
use engine_generation::drawing::{
    generate_propagation_task, PropagationOptions, PROPAGATION_FAMILIES,
};
use engine_rules::rules::check_rules;
use engine_verify::verify::verify_drawing;
use std::collections::{BTreeMap, BTreeSet};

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
    // Per-family/content issuance: the aggregate floor
    // (issued > 50) hid how thin some families are -- measured
    // 2026-12-20: symmetry_irregular 4/60, symmetry_tiling
    // 5/54, total 68/600 with 510 errors. Every real family
    // must issue at least sometimes; every invalid family or
    // content must issue exactly never.
    let mut issued_by_family: BTreeMap<String, usize> = BTreeMap::new();
    let mut issued_by_content: BTreeMap<String, usize> = BTreeMap::new();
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
                *issued_by_family
                    .entry(opts.family.clone().unwrap_or_else(|| "<none>".into()))
                    .or_default() += 1;
                *issued_by_content
                    .entry(opts.content.clone().unwrap_or_else(|| "<none>".into()))
                    .or_default() += 1;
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
    println!("fuzz issued by family: {issued_by_family:?}");
    println!("fuzz issued by content: {issued_by_content:?}");
    for family in PROPAGATION_FAMILIES {
        let n = issued_by_family.get(family).copied().unwrap_or(0);
        assert!(n >= 3, "family {family} starved in fuzz: {n} issued");
    }
    for invalid in ["bogus", "", "SYMMETRY"] {
        assert_eq!(
            issued_by_family.get(invalid).copied().unwrap_or(0),
            0,
            "invalid family {invalid:?} issued a task"
        );
    }
    for invalid in ["triple", ""] {
        assert_eq!(
            issued_by_content.get(invalid).copied().unwrap_or(0),
            0,
            "invalid content {invalid:?} issued a task"
        );
    }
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
        // Full issuance every round (measured 8x18=144): a
        // silent shortfall would shrink every criterion below
        // without failing any of them.
        assert_eq!(batch.shortfall(), 0, "round {round}: {:?}", batch.stats);
        assert_eq!(batch.tasks.len(), 18, "round {round}");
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
    assert_eq!(batch.tasks.len(), 16);
    assert_eq!(batch.shortfall(), 0);
    let mut fuzz = Fuzz(0x9A7A_7109);
    let mut mutations = 0usize;
    let mut structural_changed = 0usize;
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
            // The mutation must be a real change, not a guarded
            // no-op (measured 0 no-ops in 640).
            assert!(
                mutant.ideal != task.ideal || mutant.rules != task.rules,
                "guarded mutation was a no-op"
            );
            // Structural fingerprint sensitivity was previously
            // discarded (`let _ =`): count it. Measured
            // 612/640 change; the rest are mutations the
            // structural view legitimately abstracts away.
            if structural_fingerprint(&mutant) != structural_fingerprint(task) {
                structural_changed += 1;
            }
            assert_ne!(
                exact_fingerprint(task),
                exact_fingerprint(&mutant),
                "mutation invisible to exact fingerprint"
            );
            let sim = similarity(task, &mutant);
            assert!(sim.combined < 1.0, "mutation invisible to similarity");
            assert!((0.0..=1.0).contains(&sim.combined));
            assert_eq!(sim.combined, similarity(&mutant, task).combined);
            // Similarity components, not just the combination.
            assert!((0.0..=1.0).contains(&sim.occupancy_jaccard));
            assert!((0.0..=1.0).contains(&sim.rule_kind_jaccard));
            // Combined is the mean of its components.
            let mean =
                (sim.occupancy_jaccard + sim.content_agreement + sim.rule_kind_jaccard) / 3.0;
            assert!((sim.combined - mean).abs() < 1e-12);
            assert!((0.0..=1.0).contains(&sim.content_agreement));
        }
    }
    assert_eq!(mutations, 16 * 40);
    println!("mutation fuzz: mutations={mutations} structural_changed={structural_changed}");
    assert!(
        structural_changed >= 600,
        "structural fingerprint insensitive: {structural_changed}/640"
    );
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
    assert_eq!(report.mean_pairwise_similarity, 1.0);
    // Every single-category distribution collapses, not just
    // family (rule_kind legitimately keeps the task's several
    // kinds: measured 5 observed, entropy > 0 -- pinned so a
    // collapse there is also caught).
    for dist in [
        &report.shape,
        &report.size,
        &report.color_cells,
        &report.symbol_cells,
        &report.combo,
    ] {
        assert_eq!(dist.observed(), 1);
        assert_eq!(dist.entropy_bits, 0.0);
        assert_eq!(dist.hhi, 1.0);
        assert_eq!(dist.max_share, 1.0);
    }
    assert!(report.rule_kind_occurrence.observed() >= 2);
    assert!(report.rule_kind_occurrence.entropy_bits > 0.0);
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
    assert_eq!(batch.tasks.len(), 30);
    assert_eq!(batch.shortfall(), 0);
    // Defence: hash partition is disjoint for every modulus.
    // Count non-vacuous partitions: disjointness with an
    // empty side proves nothing (measured 43/44 both
    // non-empty; modulus 9 residue 1 holds nothing out).
    let mut both_nonempty = 0usize;
    for modulus in 2..=9u64 {
        for residue in 0..modulus {
            let (issued, held) = partition_held_out(&batch.tasks, modulus, residue);
            if !issued.is_empty() && !held.is_empty() {
                both_nonempty += 1;
            }
            assert_eq!(issued.len() + held.len(), batch.tasks.len());
            let report = held_out_combo_report(&issued, &held);
            assert!(
                report.disjoint(),
                "modulus {modulus} residue {residue} leaked {:?}",
                report.overlapping_combos
            );
            if report.held_out_combos == 0 {
                // Empty held-out side: leakage undefined, not 0.
                assert!(report.no_data, "modulus {modulus} residue {residue}");
                assert!(report.leakage_rate.is_nan());
                assert_eq!(report.leakage_rate_opt(), None);
            } else {
                assert!(!report.no_data);
                assert_eq!(report.leakage_rate, 0.0);
                assert_eq!(report.leakage_rate_opt(), Some(0.0));
            }
        }
    }
    println!("held-out partitions both-nonempty: {both_nonempty}/44");
    assert!(
        both_nonempty >= 40,
        "partitions mostly vacuous: {both_nonempty}/44"
    );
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
        // Every draw issued (measured 30/30 in all 6 rounds):
        // silently dropping failures would let the bounds
        // below pass on a shrinking, then empty, batch.
        // (An empty batch is now explicit no_data with NaN
        // rates, pinned below -- but a shrunk round would
        // still weaken every bound here, so count first.)
        assert_eq!(tasks.len(), 30, "metric round shrank");
        let report = diversity_report(&tasks);
        assert!(!report.no_data && report.pairs_compared > 0);
        assert_eq!(report.duplicate_rate, 0.0);
        assert!(
            report.mean_pairwise_similarity > 0.0 && report.mean_pairwise_similarity < 1.0,
            "mean similarity degenerate: {}",
            report.mean_pairwise_similarity
        );
        assert!(report.max_pairwise_similarity < 1.0);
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
        // The comment claims "any dimension"; height and
        // symbols were previously untested.
        assert!(
            space_bounds(w, h + 1, c, s).log10_candidate_drawings >= b.log10_candidate_drawings
        );
        assert!(
            space_bounds(w, h, c, s + 1).log10_candidate_drawings >= b.log10_candidate_drawings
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

/// Degenerate reports, pinned to the 2026-12-20
/// empty-evidence contract: zero tasks is explicit
/// `no_data` with every rate/mean `NaN` -- never numeric
/// defaults that read as findings (duplicate_rate 0 as "no
/// duplicates", similarity 0 as "maximally dissimilar",
/// entropy 0 / HHI 0 as a measured distribution). Counts
/// stay factual zeros. A singleton has real per-task rates
/// but no compared pair, so similarity alone is `no_data`.
#[test]
fn empty_and_singleton_reports_pinned() {
    let empty = diversity_report(&[]);
    // Factual counts: nothing measured, said plainly.
    assert_eq!(empty.n_tasks, 0);
    assert!(empty.no_data);
    assert_eq!(empty.n_unique_exact, 0);
    assert_eq!(empty.duplicate_tasks, 0);
    assert_eq!(empty.n_unique_structural, 0);
    assert_eq!(empty.n_unique_combos, 0);
    assert_eq!(empty.pairs_compared, 0);
    // Every derived rate/mean undefined, none zeroed.
    for (name, value) in [
        ("duplicate_rate", empty.duplicate_rate),
        ("proven_unique_rate", empty.proven_unique_rate),
        ("mean_pairwise_similarity", empty.mean_pairwise_similarity),
        ("max_pairwise_similarity", empty.max_pairwise_similarity),
        ("frac_pairs_over_0_8", empty.frac_pairs_over_0_8),
        ("frac_pairs_over_0_9", empty.frac_pairs_over_0_9),
        ("mean_filled_fraction", empty.mean_filled_fraction),
        (
            "mean_position_rule_fraction",
            empty.mean_position_rule_fraction,
        ),
    ] {
        assert!(value.is_nan(), "empty {name} must be NaN, got {value}");
    }
    assert_eq!(empty.duplicate_rate_opt(), None);
    assert_eq!(empty.proven_unique_rate_opt(), None);
    assert_eq!(empty.mean_pairwise_similarity_opt(), None);
    // Every distribution is no_data with NaN statistics --
    // not entropy 0 / effective 1 / HHI 0 dressed as a
    // measured single-category distribution.
    for dist in [
        &empty.family,
        &empty.shape,
        &empty.size,
        &empty.rule_kind_occurrence,
        &empty.rule_kind_presence,
        &empty.color_cells,
        &empty.symbol_cells,
        &empty.combo,
    ] {
        assert!(dist.no_data);
        assert_eq!(dist.total, 0);
        assert_eq!(dist.observed(), 0);
        assert_eq!(dist.top, None);
        for value in [
            dist.entropy_bits,
            dist.normalized_entropy,
            dist.effective_categories,
            dist.hhi,
            dist.max_share,
        ] {
            assert!(value.is_nan(), "empty distribution stat {value}");
        }
        assert!(dist.summary().starts_with("no_data"), "{}", dist.summary());
    }
    // The summary says no_data and prints no zeroed rate.
    let summary = empty.summary();
    assert!(summary.contains("no_data"), "{summary}");
    assert!(!summary.contains("dup_rate=0"), "{summary}");
    assert!(!summary.contains("proven_unique_rate=0"), "{summary}");

    let task = generate_propagation_task(&PropagationOptions {
        seed: Some(123),
        ..Default::default()
    })
    .unwrap()
    .unwrap();
    let single = diversity_report(std::slice::from_ref(&task));
    // Real per-task evidence: rates are measured numbers.
    assert_eq!(single.n_tasks, 1);
    assert!(!single.no_data);
    assert_eq!(single.n_unique_exact, 1);
    assert_eq!(single.duplicate_rate, 0.0);
    assert_eq!(single.proven_unique_rate, 1.0);
    assert_eq!(single.duplicate_rate_opt(), Some(0.0));
    assert_eq!(single.proven_unique_rate_opt(), Some(1.0));
    assert!(single.mean_filled_fraction.is_finite());
    assert!(single.mean_position_rule_fraction.is_finite());
    assert!(!single.family.no_data);
    assert_eq!(single.family.entropy_bits, 0.0);
    assert_eq!(single.family.hhi, 1.0);
    assert_eq!(single.family.effective_categories, 1.0);
    assert_eq!(single.family.max_share, 1.0);
    // But no pair was compared: similarity is no_data/NaN,
    // never 0-as-dissimilar, and the summary says so.
    assert_eq!(single.pairs_compared, 0);
    for (name, value) in [
        ("mean", single.mean_pairwise_similarity),
        ("max", single.max_pairwise_similarity),
        ("frac>0.8", single.frac_pairs_over_0_8),
        ("frac>0.9", single.frac_pairs_over_0_9),
    ] {
        assert!(value.is_nan(), "singleton similarity {name} = {value}");
    }
    assert_eq!(single.mean_pairwise_similarity_opt(), None);
    let summary = single.summary();
    assert!(
        summary.contains("similarity: no_data (pairs=0"),
        "{summary}"
    );
    assert!(!summary.contains("similarity: mean=0"), "{summary}");
}

#[test]
fn empty_leakage_and_zero_cell_filled_are_no_data_not_zero() {
    let task = generate_propagation_task(&PropagationOptions {
        seed: Some(123),
        ..Default::default()
    })
    .unwrap()
    .unwrap();
    // Held-out side empty: leakage denominator is zero, so a
    // numeric 0.0 reads as measured "no leakage" on no evidence.
    let issued_only = held_out_combo_report(std::slice::from_ref(&task), &[]);
    let both_empty = held_out_combo_report(&[], &[]);
    // Zero-cell grid: filled fraction denominator is zero.
    let mut zero_cell = task.clone();
    zero_cell.width = 0;
    zero_cell.height = 0;
    let zero_report = diversity_report(std::slice::from_ref(&zero_cell));
    let mut misleading = Vec::new();
    if !issued_only.leakage_rate.is_nan() {
        misleading.push(format!(
            "issued=1 held=0 leakage={}",
            issued_only.leakage_rate
        ));
    }
    if !both_empty.leakage_rate.is_nan() {
        misleading.push(format!(
            "issued=0 held=0 leakage={}",
            both_empty.leakage_rate
        ));
    }
    if !zero_report.mean_filled_fraction.is_nan() {
        misleading.push(format!(
            "zero-cell mean_filled={}",
            zero_report.mean_filled_fraction
        ));
    }
    assert!(
        misleading.is_empty(),
        "{} misleading empty values: {misleading:?}",
        misleading.len()
    );
    // Explicit no_data surface, counts stay factual.
    for report in [&issued_only, &both_empty] {
        assert!(report.no_data);
        assert_eq!(report.held_out_combos, 0);
        assert_eq!(report.leakage_rate_opt(), None);
        assert!(
            report.summary().contains("leakage=no_data"),
            "{}",
            report.summary()
        );
        assert!(
            !report.summary().contains("leakage=0"),
            "{}",
            report.summary()
        );
    }
    assert_eq!(issued_only.issued_combos, 1);
    assert_eq!(both_empty.issued_combos, 0);
    // Held-out present, issued empty: 0.0 is factual (0 of 1
    // held-out combinations issued), with the empty issued
    // side visible in counts and summary.
    let held_only = held_out_combo_report(&[], std::slice::from_ref(&task));
    assert!(!held_only.no_data);
    assert_eq!(held_only.leakage_rate, 0.0);
    assert_eq!(held_only.leakage_rate_opt(), Some(0.0));
    assert!(
        held_only.summary().contains("issued_combos=0"),
        "{}",
        held_only.summary()
    );
    // Zero-cell grid: no filled-fraction denominator.
    assert!(!zero_report.no_data);
    assert_eq!(zero_report.mean_filled_fraction_opt(), None);
    assert!(
        zero_report
            .summary()
            .contains("mean_filled_fraction=no_data"),
        "{}",
        zero_report.summary()
    );
    // Mixed zero-cell + valid: mean is over the valid grid
    // only, not diluted toward 0 by the denominator-less task.
    let valid = diversity_report(std::slice::from_ref(&task));
    let mixed = diversity_report(&[zero_cell, task.clone()]);
    assert_eq!(mixed.mean_filled_fraction, valid.mean_filled_fraction);
    assert_eq!(
        mixed.mean_filled_fraction_opt(),
        Some(valid.mean_filled_fraction)
    );
}

#[test]
fn degenerate_subdistributions_and_opt_accessors_are_no_data() {
    let mut task = generate_propagation_task(&PropagationOptions {
        seed: Some(123),
        ..Default::default()
    })
    .unwrap()
    .unwrap();
    // No rules and no filled cells: those sub-distributions
    // have zero observations even though the batch has a task.
    task.rules.clear();
    for row in task.ideal.cells.iter_mut() {
        for cell in row.iter_mut() {
            *cell = None;
        }
    }
    let report = diversity_report(std::slice::from_ref(&task));
    assert!(!report.no_data);
    assert_eq!(report.duplicate_rate, 0.0);
    assert_eq!(report.mean_filled_fraction, 0.0); // real grid, really empty
    for dist in [
        &report.rule_kind_occurrence,
        &report.rule_kind_presence,
        &report.color_cells,
        &report.symbol_cells,
    ] {
        assert!(dist.no_data);
        assert_eq!(dist.entropy_bits_opt(), None);
        assert_eq!(dist.normalized_entropy_opt(), None);
        assert_eq!(dist.effective_categories_opt(), None);
        assert_eq!(dist.hhi_opt(), None);
        assert_eq!(dist.max_share_opt(), None);
        assert!(dist.summary().starts_with("no_data"), "{}", dist.summary());
    }
    // Measured single-category distribution: opts are Some,
    // entropy 0 / HHI 1 are real measured values.
    assert_eq!(report.family.entropy_bits_opt(), Some(0.0));
    assert_eq!(report.family.hhi_opt(), Some(1.0));
    assert_eq!(report.family.max_share_opt(), Some(1.0));
    // Singleton similarity opts all None; per-task opts Some.
    assert_eq!(report.max_pairwise_similarity_opt(), None);
    assert_eq!(report.frac_pairs_over_0_8_opt(), None);
    assert_eq!(report.frac_pairs_over_0_9_opt(), None);
    assert!(report.mean_position_rule_fraction_opt().is_some());
    // Generation stats: zero attempts is no_data.
    let stats = GenerationStats::default();
    assert!(stats.no_data());
    assert_eq!(stats.yield_rate_opt(), None);
    assert_eq!(stats.rejection_rate_opt(), None);
    let stats = GenerationStats {
        attempted: 4,
        issued: 3,
        rejected_unproven: 1,
        ..Default::default()
    };
    assert!(!stats.no_data());
    assert_eq!(stats.yield_rate_opt(), Some(0.75));
    assert_eq!(stats.rejection_rate_opt(), Some(0.25));
    // Pure math fns keep their documented empty convention;
    // the report layer above is what must not present it.
    assert_eq!(shannon_entropy_bits(&[]), 0.0);
    assert_eq!(herfindahl(&[]), 0.0);
}
