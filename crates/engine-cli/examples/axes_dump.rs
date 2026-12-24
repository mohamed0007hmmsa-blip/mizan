//! Equivalence dump for axes/complexity/held_out/inference/
//! levels/planning: one JSON object per line,
//! {"case": <id>, "data": <...>}. Compared against Python by
//! rust/equivalence_axes.py. Deterministic cases only;
//! timing fields are never emitted.
//!
//! INTERNAL OPERATOR DUMP ONLY: task objects carry `task_id`,
//! `seed`, `ideal_rows`/`plain_ideal_rows` and prompts. Never
//! send this output to a model being measured. Takes no
//! arguments (audit 2026-12-20: arguments used to be silently
//! ignored, producing the identical dump).

use engine::axes::*;
use engine::blocks::Drawing;
use engine::complexity::*;
use engine::drawing::{generate_propagation_task, PropagationOptions};
use engine::held_out::*;
use engine::inference::*;
use engine::json_str;
use engine::levels::*;
use engine::planning::*;
use engine::program::Task;
use engine::rules::describe_rule;
use engine::semantic::{
    generate_arithmetic_task, generate_glyph_task, plain_rows as semantic_plain_rows,
    SemanticOptions, SemanticTask,
};

fn js(s: &str) -> String {
    json_str(s)
}

fn arr_str(items: &[String]) -> String {
    format!(
        "[{}]",
        items.iter().map(|s| js(s)).collect::<Vec<_>>().join(", ")
    )
}

fn arr_json(items: &[String]) -> String {
    format!("[{}]", items.join(", "))
}

fn bbox_json(b: (i64, i64, i64, i64)) -> String {
    format!("[{}, {}, {}, {}]", b.0, b.1, b.2, b.3)
}

fn task_json(task: &Task) -> String {
    let rules: Vec<String> = task.rules.iter().map(|r| js(&describe_rule(r))).collect();
    format!(
        "{{\"task_id\": {}, \"seed\": {}, \"width\": {}, \"height\": {}, \
         \"shape_kind\": {}, \"symbol_mode\": {}, \
         \"allowed_symbols\": {}, \"allowed_colors\": {}, \
         \"rules\": {}, \"ideal_rows\": {}, \"description\": {}, \
         \"prompt\": {}, \"unique\": {}}}",
        js(&task.task_id),
        task.seed,
        task.width,
        task.height,
        js(&task.shape_kind),
        js(&task.symbol_mode),
        arr_str(&task.allowed_symbols),
        arr_str(&task.allowed_colors),
        arr_json(&rules),
        arr_str(&task.ideal.rows_as_text()),
        js(&task.description),
        js(&task.prompt),
        task.unique
    )
}

fn emit(case: &str, data: String) {
    println!("{{\"case\": {}, \"data\": {}}}", js(case), data);
}

fn propagation(family: &str, seed: u64, size: usize) -> Task {
    generate_propagation_task(&PropagationOptions {
        seed: Some(seed),
        width: Some(size),
        height: Some(size),
        family: Some(family.to_string()),
        ..Default::default()
    })
    .unwrap()
    .expect("propagation task")
}

fn arithmetic() -> SemanticTask {
    generate_arithmetic_task(
        47,
        38,
        "+",
        &SemanticOptions {
            seed: 5,
            scale: Some(1),
            ..Default::default()
        },
    )
    .unwrap()
}

fn glyph() -> SemanticTask {
    generate_glyph_task(
        "ي",
        &SemanticOptions {
            seed: 5,
            scale: Some(1),
            ..Default::default()
        },
    )
    .unwrap()
}

fn mutant(rows: &[String]) -> String {
    // Char-safe: the old byte slice panicked on a multi-byte
    // first symbol and on empty rows.
    let mut rows = rows.to_vec();
    if let Some(first) = rows.first().cloned() {
        let mut chars = first.chars();
        if let Some(c0) = chars.next() {
            let flipped = if c0 == '.' { '#' } else { '.' };
            rows[0] = format!("{flipped}{}", chars.as_str());
        }
    }
    rows.join("\n")
}

fn main() {
    if std::env::args().len() > 1 {
        eprintln!("usage: axes_dump  (no arguments; deterministic cases on stdout)");
        std::process::exit(2);
    }
    // ---- axes: 30 seeds + registry/parameter space ----
    for seed in 0..30i64 {
        let task = generate_axes_task(seed, false).unwrap();
        let ideal_answer = task.plain_ideal_rows.join("\n");
        let ideal_result = task.verify_axes_answer(&ideal_answer);
        let mutant_result = task.verify_axes_answer(&mutant(&task.plain_ideal_rows));
        emit(
            &format!("axes-seed-{seed}"),
            format!(
                "{{\"summary\": {}, \"task\": {}, \"plain_ideal_rows\": {}, \
                 \"answer_bbox\": {}, \"segment_bboxes\": {}, \
                 \"frame_bbox\": {}, \"ideal_result\": {}, \
                 \"mutant_verdict\": {}, \"mutant_relations\": {}}}",
                axis_summary(&task).to_json(),
                task_json(&task.task),
                arr_str(&task.plain_ideal_rows),
                bbox_json(task.answer_bbox),
                arr_json(
                    &task
                        .segment_bboxes
                        .iter()
                        .map(|b| bbox_json(*b))
                        .collect::<Vec<_>>()
                ),
                match task.frame_bbox {
                    Some(b) => bbox_json(b),
                    None => "null".to_string(),
                },
                ideal_result.to_json(),
                mutant_result.verdict(),
                arr_json(
                    &mutant_result
                        .relation_results
                        .iter()
                        .map(|b| b.to_string())
                        .collect::<Vec<_>>()
                )
            ),
        );
    }
    emit("axes-parameter-space", parameter_space_size().to_json());
    emit("axes-scripts", arr_str(&list_scripts()));
    for ch in ["Ä", "ä", "ß", "ي", "a", "-", "+", "5", " "] {
        let (script, rows) = find_glyph(ch).unwrap();
        emit(
            &format!("axes-glyph-{ch}"),
            format!(
                "{{\"script\": {}, \"rows\": {}}}",
                js(&script),
                arr_str(&rows)
            ),
        );
    }
    let segs = auto_segments("سلام Ähre 42?!").unwrap();
    emit(
        "axes-auto-segments",
        arr_json(
            &segs
                .iter()
                .map(|s| {
                    format!(
                        "{{\"script\": {}, \"text\": {}}}",
                        js(&s.script),
                        js(&s.text)
                    )
                })
                .collect::<Vec<_>>(),
        ),
    );
    emit(
        "axes-distinctness-10",
        distinctness_battery(10, 0).unwrap().to_json(),
    );

    // ---- complexity: permute ----
    for (family, seed, pseed, size) in [
        ("symmetry", 11u64, 3i64, 5usize),
        ("tiling", 4, 0, 5),
        ("pyramid", 7, 5, 5),
        ("irregular", 9, 2, 9),
    ] {
        let task = propagation(family, seed, size);
        let variant = permute_task(&task, pseed).unwrap();
        let map_json = |m: &[(String, String)]| {
            format!(
                "{{{}}}",
                m.iter()
                    .map(|(k, v)| format!("{}: {}", js(k), js(v)))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        emit(
            &format!("complexity-permute-{family}-{seed}-{pseed}"),
            format!(
                "{{\"task\": {}, \"color_map\": {}, \"symbol_map\": {}, \
                 \"variant_ideal_verdict\": {}, \
                 \"original_answer_verdict\": {}, \
                 \"original_cells_matching\": {}, \"cells_changed\": {}, \
                 \"params\": {}}}",
                task_json(&variant.task),
                map_json(&variant.color_map),
                map_json(&variant.symbol_map),
                variant.variant_ideal_verdict,
                variant.original_answer_verdict,
                variant.original_cells_matching,
                variant.cells_changed,
                variant.params.to_json()
            ),
        );
    }

    // ---- complexity: composed + nested ----
    let sem = arithmetic();
    let glyph_sem = glyph();
    for (name, s, coupling, repeats) in [
        ("arith-mirror", &sem, "mirror", (2, 2)),
        ("arith-tile", &sem, "tile", (2, 2)),
        ("glyph-mirror", &glyph_sem, "mirror", (2, 2)),
        ("glyph-tile31", &glyph_sem, "tile", (3, 1)),
    ] {
        let composed = compose_semantic(s, coupling, repeats, false).unwrap();
        let rows = composed_plain_rows(&composed);
        emit(
            &format!("complexity-composed-{name}"),
            format!(
                "{{\"task\": {}, \"plain_rows\": {}, \"params\": {}, \
                 \"perfect\": {}, \"mutant\": {}}}",
                task_json(&composed.task),
                arr_str(&rows),
                composed.params.to_json(),
                composed
                    .score(&PlainAnswer::Text(rows.join("\n")))
                    .to_json(),
                composed.score(&PlainAnswer::Text(mutant(&rows))).to_json()
            ),
        );
    }
    for (name, s, transforms, map) in [
        ("arith-rotate90", &sem, vec!["rotate90"], None),
        ("arith-rotate180", &sem, vec!["rotate180"], None),
        ("glyph-transpose", &glyph_sem, vec!["transpose"], None),
        (
            "glyph-relabel",
            &glyph_sem,
            vec!["reflect_vertical"],
            Some(vec![
                (glyph_sem.symbol.clone(), "@".to_string()),
                (
                    glyph_sem.dot_symbol.clone().unwrap_or_else(|| "-".into()),
                    "%".to_string(),
                ),
            ]),
        ),
    ] {
        let nested = nested_semantic(s, &transforms, map.as_deref(), false).unwrap();
        let rows = nested_plain_rows(&nested);
        let base_rows = semantic_plain_rows(s);
        emit(
            &format!("complexity-nested-{name}"),
            format!(
                "{{\"task\": {}, \"plain_rows\": {}, \"params\": {}, \
                 \"final_symbol\": {}, \"final_dot_symbol\": {}, \
                 \"perfect\": {}, \"base_submitted\": {}}}",
                task_json(&nested.task),
                arr_str(&rows),
                nested.params.to_json(),
                js(&nested.final_symbol),
                match &nested.final_dot_symbol {
                    Some(d) => js(d),
                    None => "null".to_string(),
                },
                nested.score(&PlainAnswer::Text(rows.join("\n"))).to_json(),
                nested
                    .score(&PlainAnswer::Text(base_rows.join("\n")))
                    .to_json()
            ),
        );
    }

    // ---- complexity: bundle ----
    for (seed, k) in [(7u64, 4i64), (0, 9), (13, 3)] {
        let bundle = generate_bundle(k, seed, 9, 9, None).unwrap();
        let answers: Vec<BundleAnswer> = bundle
            .items
            .iter()
            .map(|i| BundleAnswer::Drawing(i.task.ideal.clone()))
            .collect();
        let mut broken = answers.clone();
        broken[0] = BundleAnswer::Drawing(Drawing::from_cells(
            bundle.items[0].task.width,
            bundle.items[0].task.height,
            Vec::new(),
        ));
        emit(
            &format!("complexity-bundle-{seed}-{k}"),
            format!(
                "{{\"families\": {}, \"items\": {}, \"params\": {}, \
                 \"perfect\": {}, \"broken\": {}}}",
                arr_str(&bundle.families()),
                arr_json(
                    &bundle
                        .items
                        .iter()
                        .map(|i| format!(
                            "{{\"family\": {}, \"attempts\": {}, \
                             \"task\": {}}}",
                            js(&i.family),
                            i.attempts,
                            task_json(&i.task)
                        ))
                        .collect::<Vec<_>>()
                ),
                bundle.params.to_json(),
                score_bundle(&bundle, &answers).unwrap().to_json(),
                score_bundle(&bundle, &broken).unwrap().to_json()
            ),
        );
    }
    for scores in [&[1.0, 0.0, 1.0][..], &[0.5, 0.25, 0.75, 1.0][..]] {
        let (mean, minimum, stdev, variance, range) = fluctuation_stats(scores).unwrap();
        emit(
            &format!("complexity-fluctuation-{}", scores.len()),
            format!(
                "{{\"mean\": {mean}, \"minimum\": {minimum}, \
                 \"stdev\": {stdev}, \"variance\": {variance}, \
                 \"range\": {range}}}"
            ),
        );
    }

    // ---- complexity: primed ----
    for (family, seed, pseed) in [("tiling", 4u64, 2u64), ("symmetry", 11, 0)] {
        let task = propagation(family, seed, 5);
        let primed = prime_task(&task, pseed, None).unwrap();
        emit(
            &format!("complexity-primed-{family}-{seed}-{pseed}"),
            format!(
                "{{\"task\": {}, \"decoy_rows\": {}, \
                 \"decoy_verdict\": {}, \"decoy_cell_distance\": {}, \
                 \"params\": {}}}",
                task_json(&primed.task),
                arr_str(&primed.decoy.rows_as_text()),
                primed.decoy_verdict,
                primed.decoy_cell_distance,
                primed.params.to_json()
            ),
        );
    }
    let primed_sem = prime_semantic_task(&sem, "84").unwrap();
    emit(
        "complexity-primed-semantic",
        format!(
            "{{\"task\": {}, \"wrong_answer\": {}, \
             \"wrong_answer_distance\": {}, \"params\": {}}}",
            task_json(&primed_sem.semantic.task),
            js(&primed_sem.wrong_answer),
            primed_sem.wrong_answer_distance,
            primed_sem.params.to_json()
        ),
    );

    // ---- complexity: checksum ----
    let rows = semantic_plain_rows(&sem);
    let checksum = checksum_of_drawing(sem.ideal());
    let good = format!("{}\n{}", rows.join("\n"), format_checksum(&checksum));
    for (name, answer) in [
        ("good", good.clone()),
        (
            "mutant",
            format!("{}\n{}", mutant(&rows), format_checksum(&checksum)),
        ),
        ("no-checksum", rows.join("\n")),
        (
            "bad-rows",
            format!(
                "{}\nCOUNT {}\nROWS 1,2",
                rows.join("\n"),
                checksum.total_filled
            ),
        ),
    ] {
        emit(
            &format!("complexity-checksum-{name}"),
            verify_semantic_with_checksum(&sem, &answer).to_json(),
        );
    }
    emit(
        "complexity-checksum-detection",
        detection_stats_json(&measure_single_cell_detection(sem.ideal(), Some("@"))),
    );
    emit(
        "complexity-checksum-instruction",
        js(&add_self_verification_to_prompt("P.", 5)),
    );

    // ---- complexity: audit selection + freshness ----
    let candidates = generate_audit_candidates(1, &["pyramid"], 5, 1).unwrap();
    let selection = select_by_audit(&candidates, 2.0, false).unwrap();
    emit(
        "complexity-audit-selection",
        format!(
            "{{\"selection\": {}, \"params\": {}}}",
            selection.to_json(),
            selection.params.to_json()
        ),
    );
    emit(
        "complexity-freshness-battery",
        estimate_freshness_battery("tiling", &[1, 2, 3, 4, 5], 5, 5)
            .unwrap()
            .to_json(),
    );

    // ---- planning ----
    for seed in [1i64, 2] {
        let mut gen = PlanningTaskGenerator::new(seed);
        for band in ["small", "medium", "large"] {
            let task = gen.next_task(band).unwrap();
            emit(
                &format!("planning-{seed}-{band}"),
                format!(
                    "{{\"task\": {}, \"prompt\": {}, \
                     \"reference_score\": {}, \"empty_score\": {}, \
                     \"junk_score\": {}}}",
                    task.to_json(),
                    js(&task.prompt),
                    score_planning(&task.reference_solution, &task).to_json(),
                    score_planning("", &task).to_json(),
                    score_planning("hello world", &task).to_json()
                ),
            );
        }
    }
    let rank_a: Vec<(String, f64)> = [
        ("m1".to_string(), 90.0),
        ("m2".to_string(), 80.0),
        ("m3".to_string(), 80.0),
        ("m4".to_string(), 10.0),
    ]
    .to_vec();
    let rank_b: Vec<(String, f64)> = rank_a.iter().map(|(k, v)| (k.clone(), 100.0 - v)).collect();
    emit(
        "planning-spearman",
        match spearman(&rank_a, &rank_b) {
            Some(v) => v.to_string(),
            None => "null".to_string(),
        },
    );

    // ---- levels ----
    let bands: Vec<String> = [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10)]
        .iter()
        .map(|(w, h)| difficulty_band(*w, *h).to_string())
        .collect();
    emit("levels-bands", arr_json(&bands));
    for (name, pairs) in [
        ("monotone", vec![(0, 1.0), (1, 1.0), (2, 0.0)]),
        ("nonmonotone", vec![(0, 0.0), (2, 1.0), (1, 0.5)]),
        ("none", vec![(0, 0.0), (1, 0.0)]),
    ] {
        emit(
            &format!("levels-from-bands-{name}"),
            level_from_bands("model-x", &pairs).to_json(),
        );
    }
    let ladder = ladder_tasks(Some(42), 3).unwrap();
    emit(
        "levels-ladder-42-3",
        arr_json(&ladder.iter().map(task_json).collect::<Vec<_>>()),
    );

    // ---- inference ----
    let task = propagation("symmetry", 11, 5);
    let items = make_inference_tasks(&task).unwrap();
    for (i, item) in items.iter().enumerate() {
        emit(
            &format!("inference-{i}-{}", item.kind),
            format!(
                "{{\"item\": {}, \"ideal_result\": {}, \
                 \"wrong_result\": {}}}",
                item.to_json(),
                verify_inference(item, &item.ideal_answer)
                    .unwrap()
                    .to_json(),
                verify_inference(item, "nonsense answer here")
                    .unwrap()
                    .to_json()
            ),
        );
    }

    // ---- held_out ----
    let issued_spec = issued_family_spec();
    let held_spec = held_out_family_spec();
    let spec_json = |s: &FamilySpec| {
        format!(
            "{{\"width\": {}, \"height\": {}, \"shape_kind\": {}, \
             \"rule_kinds\": {}, \"n_rules\": {}, \"symbol_mode\": {}, \
             \"colors\": {}, \"symbols\": {}}}",
            s.width,
            s.height,
            js(&s.shape_kind),
            arr_str(&s.rule_kinds),
            s.n_rules,
            js(&s.symbol_mode),
            arr_str(&s.colors),
            arr_str(&s.symbols)
        )
    };
    emit(
        "held-out-specs",
        format!(
            "{{\"issued\": {}, \"held_out\": {}}}",
            spec_json(&issued_spec),
            spec_json(&held_spec)
        ),
    );
    let opts = BuildOptions {
        seed: Some(41),
        ..BuildOptions::default()
    };
    let (issued, held) = build_held_out_pair(&opts).unwrap();
    emit(
        "held-out-pair-41",
        format!(
            "{{\"issued\": {}, \"held_out\": {}, \
             \"schema_disjoint\": {}}}",
            arr_json(&issued.iter().map(task_json).collect::<Vec<_>>()),
            arr_json(&held.iter().map(task_json).collect::<Vec<_>>()),
            families_schema_disjoint(&issued, &held)
        ),
    );
    let measurement = measure_held_out(|t| Ok(t.ideal.clone()), &issued, &held).unwrap();
    emit("held-out-measure-ideal", measurement.to_json());
    let failing =
        measure_held_out(|_| Err("RuntimeError: boom".to_string()), &issued, &held).unwrap();
    emit("held-out-measure-failing", failing.to_json());
    for (name, totals, delta) in [
        ("three", vec![1.0, 2.0, 3.0], 1.0),
        ("one", vec![2.0], 1.0),
        ("constant", vec![2.0, 2.0, 2.0], 0.5),
    ] {
        emit(
            &format!("held-out-repeated-stats-{name}"),
            repeated_exam_stats(&totals, delta).unwrap().to_json(),
        );
    }
}

fn composed_plain_rows(composed: &ComposedTask) -> Vec<String> {
    // Plain rows via the semantic symbol/dot characters.
    let sem = &composed.semantic;
    composed
        .ideal()
        .cells
        .iter()
        .map(|row| {
            row.iter()
                .map(|cell| match cell {
                    None => ".".to_string(),
                    Some(b) => {
                        if Some(&b.symbol) == sem.internal_dot.as_ref() {
                            sem.dot_symbol.clone().unwrap()
                        } else {
                            sem.symbol.clone()
                        }
                    }
                })
                .collect::<Vec<_>>()
                .join("")
        })
        .collect()
}

fn nested_plain_rows(nested: &NestedTask) -> Vec<String> {
    nested
        .ideal()
        .cells
        .iter()
        .map(|row| {
            row.iter()
                .map(|cell| match cell {
                    None => ".".to_string(),
                    Some(b) => {
                        // Internal token of final dot vs final symbol:
                        // compare through internal_token round trip.
                        let dot_internal = nested
                            .final_dot_symbol
                            .as_ref()
                            .map(|d| internal_token(d).unwrap());
                        if Some(&b.symbol) == dot_internal.as_ref() {
                            nested.final_dot_symbol.clone().unwrap()
                        } else {
                            nested.final_symbol.clone()
                        }
                    }
                })
                .collect::<Vec<_>>()
                .join("")
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mutant_flips_first_cell_char_safely() {
        assert_eq!(mutant(&[".#".into(), "..".into()]), "##\n..");
        assert_eq!(mutant(&["#.".into()]), "..");
        assert_eq!(mutant(&["\u{1f600}#".into()]), ".#");
        assert_eq!(mutant(&[]), "");
        assert_eq!(mutant(&["".into()]), "");
    }

    #[test]
    fn empirical_laws_mutant_and_json_arrays() {
        // Correspondence for lean/EmpiricalExamples.lean:
        // mutant changes exactly the first cell (or nothing
        // on empty), preserves row count and other rows;
        // mutant is an involution on non-empty first rows
        // whose first cell is '.' or '#'.
        let rows = vec![".#".to_string(), "..".to_string()];
        let m = mutant(&rows);
        assert_ne!(m, rows.join("\n"));
        assert_eq!(
            mutant(&m.lines().map(|l| l.to_string()).collect::<Vec<_>>()),
            rows.join("\n")
        );
        assert_eq!(arr_str(&[]), "[]");
        assert_eq!(arr_json(&[]), "[]");
        assert_eq!(bbox_json((1, 2, 3, 4)), "[1, 2, 3, 4]");
    }
}
