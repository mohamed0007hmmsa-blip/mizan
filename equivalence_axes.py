#!/usr/bin/env python3
"""Equivalence: Python engine vs Rust port for axes, complexity,
held_out, inference, levels, planning.

Runs rust/crates/engine-cli/examples/axes_dump.rs (JSON lines) and recomputes every
case with the Python engine, comparing deep equality (tuples
normalised to lists). Prints exact match counts per category and
exits nonzero on any mismatch.

Usage: python3 rust/equivalence_axes.py [--no-build]
"""

import json
import os
import subprocess
import sys
from types import SimpleNamespace

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

from engine.axes import (  # noqa: E402
    auto_segments, axis_summary, distinctness_battery, find_glyph,
    generate_axes_task, list_scripts, parameter_space_size,
)
from engine.blocks import Drawing  # noqa: E402
from engine.complexity import (  # noqa: E402
    _plain_rows, _semantic_plain_maps, add_self_verification_to_prompt,
    audit_selected_battery, checksum_of_drawing, compose_semantic,
    estimate_freshness_battery, fluctuation_stats, format_checksum,
    generate_audit_candidates, generate_bundle,
    measure_single_cell_detection, nested_semantic, permute_task,
    prime_semantic_task, prime_task, score_bundle, select_by_audit,
    verify_semantic_with_checksum,
)
from engine.drawing import generate_propagation_task  # noqa: E402
from engine.held_out import (  # noqa: E402
    HELD_OUT_FAMILY_SPEC, ISSUED_FAMILY_SPEC, build_held_out_pair,
    families_schema_disjoint, measure_held_out, repeated_exam_stats,
)
from engine.inference import make_inference_tasks, verify_inference  # noqa: E402
from engine.levels import (  # noqa: E402
    difficulty_band, ladder_tasks, level_from_bands,
)
from engine.planning import (  # noqa: E402
    PlanningTaskGenerator, score_planning, spearman,
)
from engine.rules import describe_rule  # noqa: E402
from engine.semantic import (  # noqa: E402
    _plain_rows as semantic_plain_rows, generate_arithmetic_task,
    generate_glyph_task,
)


def norm(value):
    if isinstance(value, tuple):
        return [norm(v) for v in value]
    if isinstance(value, list):
        return [norm(v) for v in value]
    if isinstance(value, dict):
        return {k: norm(v) for k, v in value.items()}
    return value


def task_dict(task):
    return {
        "task_id": task.task_id,
        "seed": task.seed,
        "width": task.width,
        "height": task.height,
        "shape_kind": task.shape_kind,
        "symbol_mode": task.symbol_mode,
        "allowed_symbols": list(task.allowed_symbols),
        "allowed_colors": list(task.allowed_colors),
        "rules": [describe_rule(r) for r in task.rules],
        "ideal_rows": list(task.ideal.rows_as_text()),
        "description": task.description,
        "prompt": task.prompt,
        "unique": task.unique,
    }


def mutant(rows):
    rows = list(rows)
    first = rows[0]
    flipped = "#" if first.startswith(".") else "."
    rows[0] = flipped + first[1:]
    return "\n".join(rows)


def propagation(family, seed, size):
    task = generate_propagation_task(
        seed=seed, width=size, height=size, family=family)
    assert task is not None
    return task


def arithmetic():
    return generate_arithmetic_task(47, 38, op="+", scale=1, seed=5)


def glyph():
    return generate_glyph_task("ي", scale=1, seed=5)


def python_cases():
    cases = {}

    # ---- axes ----
    for seed in range(30):
        task = generate_axes_task(seed, certify=False)
        ideal = task.verify_axes_answer("\n".join(task.plain_ideal_rows))
        mut = task.verify_axes_answer(mutant(task.plain_ideal_rows))
        cases[f"axes-seed-{seed}"] = {
            "summary": axis_summary(task),
            "task": task_dict(task.task),
            "plain_ideal_rows": list(task.plain_ideal_rows),
            "answer_bbox": list(task.answer_bbox),
            "segment_bboxes": [list(b) for b in task.segment_bboxes],
            "frame_bbox": (list(task.frame_bbox)
                           if task.frame_bbox else None),
            "ideal_result": ideal.to_dict(),
            "mutant_verdict": mut.verdict,
            "mutant_relations": list(mut.relation_results),
        }
    cases["axes-parameter-space"] = parameter_space_size()
    cases["axes-scripts"] = list(list_scripts())
    for ch in ["Ä", "ä", "ß", "ي", "a", "-", "+", "5", " "]:
        script, rows = find_glyph(ch)
        cases[f"axes-glyph-{ch}"] = {"script": script, "rows": list(rows)}
    cases["axes-auto-segments"] = [
        {"script": s.script, "text": s.text}
        for s in auto_segments("سلام Ähre 42?!")
    ]
    cases["axes-distinctness-10"] = distinctness_battery(10, 0)

    # ---- complexity: permute ----
    for family, seed, pseed, size in [("symmetry", 11, 3, 5),
                                      ("tiling", 4, 0, 5),
                                      ("pyramid", 7, 5, 5),
                                      ("irregular", 9, 2, 9)]:
        task = propagation(family, seed, size)
        variant = permute_task(task, seed=pseed)
        cases[f"complexity-permute-{family}-{seed}-{pseed}"] = {
            "task": task_dict(variant.task),
            "color_map": dict(variant.color_map),
            "symbol_map": dict(variant.symbol_map),
            "variant_ideal_verdict": variant.variant_ideal_verdict,
            "original_answer_verdict": variant.original_answer_verdict,
            "original_cells_matching": variant.original_cells_matching,
            "cells_changed": variant.cells_changed,
            "params": variant.params.to_dict(),
        }

    # ---- complexity: composed + nested ----
    sem = arithmetic()
    glyph_sem = glyph()
    for name, s, coupling, repeats in [
            ("arith-mirror", sem, "mirror", (2, 2)),
            ("arith-tile", sem, "tile", (2, 2)),
            ("glyph-mirror", glyph_sem, "mirror", (2, 2)),
            ("glyph-tile31", glyph_sem, "tile", (3, 1))]:
        composed = compose_semantic(s, coupling, repeats, certify=False)
        _, reverse = _semantic_plain_maps(s)
        rows = list(_plain_rows(composed.ideal, reverse))
        cases[f"complexity-composed-{name}"] = {
            "task": task_dict(composed.task),
            "plain_rows": rows,
            "params": composed.params.to_dict(),
            "perfect": composed.score("\n".join(rows)).to_dict(),
            "mutant": composed.score(mutant(rows)).to_dict(),
        }
    for name, s, transforms, smap in [
            ("arith-rotate90", sem, ("rotate90",), None),
            ("arith-rotate180", sem, ("rotate180",), None),
            ("glyph-transpose", glyph_sem, ("transpose",), None),
            ("glyph-relabel", glyph_sem, ("reflect_vertical",),
             {glyph_sem.symbol: "@",
              (glyph_sem.dot_symbol or "-"): "%"})]:
        nested = nested_semantic(s, transforms, smap, certify=False)
        plain_to_internal, _ = nested._final_maps()
        reverse = {v: k for k, v in plain_to_internal.items()}
        rows = list(_plain_rows(nested.ideal, reverse))
        base_rows = list(semantic_plain_rows(s))
        cases[f"complexity-nested-{name}"] = {
            "task": task_dict(nested.task),
            "plain_rows": rows,
            "params": nested.params.to_dict(),
            "final_symbol": nested.final_symbol,
            "final_dot_symbol": nested.final_dot_symbol,
            "perfect": nested.score("\n".join(rows)).to_dict(),
            "base_submitted": nested.score(
                "\n".join(base_rows)).to_dict(),
        }

    # ---- complexity: bundle ----
    for seed, k in [(7, 4), (0, 9), (13, 3)]:
        bundle = generate_bundle(k=k, seed=seed, width=9, height=9)
        answers = [item.task.ideal for item in bundle.items]
        broken = list(answers)
        broken[0] = Drawing.from_cells(
            bundle.items[0].task.width, bundle.items[0].task.height, [])
        cases[f"complexity-bundle-{seed}-{k}"] = {
            "families": list(bundle.families),
            "items": [{"family": item.family,
                       "attempts": item.attempts,
                       "task": task_dict(item.task)}
                      for item in bundle.items],
            "params": bundle.params.to_dict(),
            "perfect": score_bundle(bundle, answers).to_dict(),
            "broken": score_bundle(bundle, broken).to_dict(),
        }
    for scores in ([1.0, 0.0, 1.0], [0.5, 0.25, 0.75, 1.0]):
        cases[f"complexity-fluctuation-{len(scores)}"] = \
            fluctuation_stats(scores)

    # ---- complexity: primed ----
    for family, seed, pseed in [("tiling", 4, 2), ("symmetry", 11, 0)]:
        task = propagation(family, seed, 5)
        primed = prime_task(task, seed=pseed)
        cases[f"complexity-primed-{family}-{seed}-{pseed}"] = {
            "task": task_dict(primed.task),
            "decoy_rows": list(primed.decoy.rows_as_text()),
            "decoy_verdict": primed.decoy_verdict,
            "decoy_cell_distance": primed.decoy_cell_distance,
            "params": primed.params.to_dict(),
        }
    primed_sem = prime_semantic_task(sem, "84")
    cases["complexity-primed-semantic"] = {
        "task": task_dict(primed_sem.semantic.task),
        "wrong_answer": primed_sem.wrong_answer,
        "wrong_answer_distance": primed_sem.wrong_answer_distance,
        "params": primed_sem.params.to_dict(),
    }

    # ---- complexity: checksum ----
    rows = list(semantic_plain_rows(sem))
    checksum = checksum_of_drawing(sem.ideal)
    good = "\n".join(rows) + "\n" + format_checksum(checksum)
    for name, answer in [
            ("good", good),
            ("mutant", mutant(rows) + "\n" + format_checksum(checksum)),
            ("no-checksum", "\n".join(rows)),
            ("bad-rows", "\n".join(rows)
             + f"\nCOUNT {checksum.total_filled}\nROWS 1,2")]:
        cases[f"complexity-checksum-{name}"] = \
            verify_semantic_with_checksum(sem, answer).to_dict()
    cases["complexity-checksum-detection"] = \
        measure_single_cell_detection(sem.ideal, swap_symbol="@")
    cases["complexity-checksum-instruction"] = \
        add_self_verification_to_prompt("P.", 5)

    # ---- complexity: audit selection + freshness ----
    candidates = generate_audit_candidates(
        seed=1, families=("pyramid",), size=5, per_family=1)
    selection = select_by_audit(candidates, threshold=2.0,
                                require_not_solved=False)
    cases["complexity-audit-selection"] = {
        "selection": selection.to_dict(),
        "params": selection.params.to_dict(),
    }
    cases["complexity-freshness-battery"] = estimate_freshness_battery(
        "tiling", [1, 2, 3, 4, 5], width=5, height=5)

    # ---- planning ----
    for seed in (1, 2):
        gen = PlanningTaskGenerator(seed)
        for band in ("small", "medium", "large"):
            task = gen.next_task(band)
            cases[f"planning-{seed}-{band}"] = {
                "task": task.to_dict(),
                "prompt": task.prompt,
                "reference_score": score_planning(
                    task.reference_solution, task),
                "empty_score": score_planning("", task),
                "junk_score": score_planning("hello world", task),
            }
    rank_a = {"m1": 90.0, "m2": 80.0, "m3": 80.0, "m4": 10.0}
    rank_b = {k: 100.0 - v for k, v in rank_a.items()}
    cases["planning-spearman"] = spearman(rank_a, rank_b)

    # ---- levels ----
    cases["levels-bands"] = [
        difficulty_band(SimpleNamespace(width=w, height=h))
        for w, h in [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8),
                     (10, 10)]
    ]
    for name, pairs in [
            ("monotone", [(0, 1.0), (1, 1.0), (2, 0.0)]),
            ("nonmonotone", [(0, 0.0), (2, 1.0), (1, 0.5)]),
            ("none", [(0, 0.0), (1, 0.0)])]:
        report = level_from_bands("model-x", pairs)
        cases[f"levels-from-bands-{name}"] = {
            "model": report.model,
            "level": report.level,
            "bands": [{"band": b.band, "solved": b.solved,
                       "attempted": b.attempted}
                      for b in report.bands],
            "solves": report.solves,
            "attempted": report.attempted,
        }
    cases["levels-ladder-42-3"] = [
        task_dict(t) for t in ladder_tasks(seed=42, n_bands=3)]

    # ---- inference ----
    task = propagation("symmetry", 11, 5)
    for i, item in enumerate(make_inference_tasks(task)):
        cases[f"inference-{i}-{item.kind}"] = {
            "item": item.to_dict(),
            "ideal_result": verify_inference(
                item, item.ideal_answer).to_dict(),
            "wrong_result": verify_inference(
                item, "nonsense answer here").to_dict(),
        }

    # ---- held_out ----
    def spec_dict(spec):
        return {
            "width": spec["width"],
            "height": spec["height"],
            "shape_kind": spec["shape_kind"],
            "rule_kinds": list(spec["rule_kinds"]),
            "n_rules": spec["n_rules"],
            "symbol_mode": spec["symbol_mode"],
            "colors": list(spec["colors"]),
            "symbols": list(spec["symbols"]),
        }

    cases["held-out-specs"] = {
        "issued": spec_dict(ISSUED_FAMILY_SPEC),
        "held_out": spec_dict(HELD_OUT_FAMILY_SPEC),
    }
    issued, held = build_held_out_pair(seed=41)
    cases["held-out-pair-41"] = {
        "issued": [task_dict(t) for t in issued],
        "held_out": [task_dict(t) for t in held],
        "schema_disjoint": families_schema_disjoint(issued, held),
    }
    cases["held-out-measure-ideal"] = measure_held_out(
        lambda t: t.ideal, issued, held).to_dict()

    def failing(task):
        raise RuntimeError("boom")

    cases["held-out-measure-failing"] = measure_held_out(
        failing, issued, held).to_dict()
    for name, totals, delta in [("three", [1.0, 2.0, 3.0], 1.0),
                                ("one", [2.0], 1.0),
                                ("constant", [2.0, 2.0, 2.0], 0.5)]:
        cases[f"held-out-repeated-stats-{name}"] = \
            repeated_exam_stats(totals, delta)

    return {k: norm(v) for k, v in cases.items()}


def first_diff(a, b, path=""):
    if type(a) is not type(b) and not (
            isinstance(a, (int, float)) and isinstance(b, (int, float))
            and not isinstance(a, bool) and not isinstance(b, bool)):
        return f"{path}: type {type(a).__name__} != {type(b).__name__}: {a!r} vs {b!r}"
    if isinstance(a, dict):
        if set(a) != set(b):
            return f"{path}: keys {sorted(a)} != {sorted(b)}"
        for k in a:
            d = first_diff(a[k], b[k], f"{path}.{k}")
            if d:
                return d
        return None
    if isinstance(a, list):
        if len(a) != len(b):
            return f"{path}: len {len(a)} != {len(b)}"
        for i, (x, y) in enumerate(zip(a, b)):
            d = first_diff(x, y, f"{path}[{i}]")
            if d:
                return d
        return None
    if a != b:
        return f"{path}: {a!r} != {b!r}"
    return None


def main():
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/workspace/.cargo/bin") + ":" + env["PATH"]
    env["RUSTUP_HOME"] = os.path.expanduser("~/workspace/.rustup")
    env["CARGO_HOME"] = os.path.expanduser("~/workspace/.cargo")
    if "--no-build" not in sys.argv:
        subprocess.run(
            ["cargo", "build", "-p", "engine-cli", "--example", "axes_dump"],
            cwd=os.path.join(ROOT, "rust"), env=env, check=True)
    binary = os.path.join(ROOT, "rust", "target", "debug", "examples",
                          "axes_dump")
    out = subprocess.run([binary], capture_output=True, text=True,
                         check=True)
    rust_cases = {}
    for line in out.stdout.splitlines():
        if line.strip():
            entry = json.loads(line)
            rust_cases[entry["case"]] = entry["data"]
    py_cases = python_cases()

    categories = {}
    failures = []
    for case in sorted(set(py_cases) | set(rust_cases)):
        category = case.split("-")[0]
        total, matched = categories.get(category, (0, 0))
        total += 1
        if case not in py_cases:
            failures.append(f"{case}: missing in Python")
        elif case not in rust_cases:
            failures.append(f"{case}: missing in Rust dump")
        else:
            diff = first_diff(py_cases[case], rust_cases[case], case)
            if diff:
                failures.append(diff)
            else:
                matched += 1
        categories[category] = (total, matched)

    total = sum(t for t, _ in categories.values())
    matched = sum(m for _, m in categories.values())
    for category in sorted(categories):
        t, m = categories[category]
        print(f"{category}: {m}/{t} exact")
    print(f"TOTAL: {matched}/{total} exact")
    for failure in failures[:20]:
        print("MISMATCH:", failure[:500])
    return 0 if matched == total else 1


if __name__ == "__main__":
    sys.exit(main())
