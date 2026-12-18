"""Tests for creative complexity mechanisms (engine.complexity).

Mohamed 2026-12-18: radical improvements making the
NecessaryGate proof bite in practice -- permutation variants,
composed semantic+coupling layers, nested encoding, cross-
family bundle breadth, priming resistance, self-verification
checksum, audit-driven selection.  Every mechanism is tested
with its measured parameters; limitations are tested as
witnesses (checksum symbol-swap blindness, audit cost is
documented in the module, not re-measured here beyond 5x5).
"""

import unittest

from engine.blocks import Block, Drawing
from engine.complexity import (
    BUNDLE_FAMILIES,
    audit_selected_battery,
    checksum_of_drawing,
    compose_semantic,
    estimate_freshness_battery,
    falling_factorial,
    fluctuation_stats,
    format_checksum,
    generate_bundle,
    measure_single_cell_detection,
    nested_semantic,
    parse_answer_with_checksum,
    permutation_counts,
    permute_task,
    prime_semantic_task,
    prime_task,
    score_bundle,
    score_checksum,
    select_by_audit,
    transform_drawing,
    verify_semantic_with_checksum,
)
from engine.drawing import generate_propagation_task
from engine.semantic import (
    generate_arithmetic_task,
    generate_glyph_task,
)
from engine.verify import verify_drawing


def plain_rows(sem, drawing):
    reverse = {sem.internal_symbol: sem.symbol}
    if sem.internal_dot and sem.dot_symbol:
        reverse[sem.internal_dot] = sem.dot_symbol
    return ["".join(reverse.get(b.symbol, b.symbol) if b else "."
                    for b in row) for row in drawing.cells]


class TestPermutationVariants(unittest.TestCase):
    def setUp(self):
        self.task = generate_propagation_task(
            seed=11, width=13, height=13, family="symmetry_tiling")
        self.assertIsNotNone(self.task)

    def test_variant_ideal_scores_one_original_fails(self):
        v = permute_task(self.task, seed=3)
        self.assertEqual(v.variant_ideal_verdict, 1.0)
        self.assertLess(v.original_answer_verdict, 1.0)
        self.assertGreater(v.cells_changed, 0)
        self.assertEqual(
            verify_drawing(v.task, v.task.ideal).verdict, 1.0)
        self.assertEqual(
            verify_drawing(v.task, self.task.ideal).verdict, 0.0)

    def test_seed_deterministic_and_seed_varies(self):
        a = permute_task(self.task, seed=3)
        b = permute_task(self.task, seed=3)
        self.assertEqual(a.task.ideal, b.task.ideal)
        self.assertEqual(a.color_map, b.color_map)
        ideals = {permute_task(self.task, seed=s).task.ideal
                  for s in range(6)}
        self.assertGreater(len(ideals), 1)

    def test_permutation_counts_measured(self):
        # 4 colours, 4 symbols; ideal uses 2 of each.
        p_total, p_eff = permutation_counts(self.task)
        self.assertEqual(p_total, 24 * 24)
        self.assertEqual(p_eff, falling_factorial(4, 2) ** 2)
        v = permute_task(self.task, seed=1)
        self.assertEqual(v.params.permutation_count_P, p_total)
        self.assertEqual(v.params.freshness_space_N, p_eff)
        self.assertEqual(v.params.extra["P_effective"], p_eff)

    def test_prompt_consistent_with_variant_labels(self):
        v = permute_task(self.task, seed=5)
        for color in v.task.allowed_colors:
            self.assertIn(color, v.prompt)
        self.assertEqual(v.task.unique, self.task.unique)
        self.assertEqual(len(v.task.rules), len(self.task.rules))

    def test_single_label_alphabet_expanded(self):
        task = generate_propagation_task(
            seed=11, width=9, height=9, family="symmetry")
        v = permute_task(task, seed=2)
        self.assertEqual(v.variant_ideal_verdict, 1.0)
        self.assertLess(v.original_answer_verdict, 1.0)
        self.assertGreaterEqual(len(v.task.allowed_colors), 2)
        self.assertGreaterEqual(len(v.task.allowed_symbols), 2)

    def test_semantic_task_refused(self):
        sem = generate_arithmetic_task(47, 58, seed=1, scale=1)
        with self.assertRaises(ValueError):
            permute_task(sem.task, seed=1)


class TestComposed(unittest.TestCase):
    def setUp(self):
        self.sem = generate_arithmetic_task(47, 58, seed=1, scale=1)
        self.wrong = generate_arithmetic_task(46, 58, seed=2, scale=1)

    def test_mirror_ideal_certified_and_perfect(self):
        c = compose_semantic(self.sem, coupling="mirror")
        self.assertTrue(c.task.unique)
        self.assertEqual(c.task.width, 2 * self.sem.ideal.width)
        r = c.score(c.ideal)
        self.assertEqual(r.verdict, 1.0)
        self.assertEqual(r.classification, "correct-perfect")
        self.assertEqual(r.semantic_errors, 0)
        self.assertEqual(r.coupling_errors, 0)
        self.assertTrue(r.semantic_correct)
        self.assertEqual(c.params.breadth_k, 2)
        self.assertIsNone(c.params.audit_gain)  # private rules

    def test_mirror_separates_semantic_and_coupling(self):
        c = compose_semantic(self.sem, coupling="mirror")
        # Break only the mirror: remove one right-half cell.
        victim = [b for b in c.ideal.filled_cells()
                  if b.x >= c.base_width][0]
        broken = Drawing.from_cells(
            c.task.width, c.task.height,
            [b for b in c.ideal.filled_cells() if b is not victim])
        r = c.score(broken)
        self.assertEqual(r.classification,
                         "semantic-ok-coupling-broken")
        self.assertEqual(r.semantic_errors, 0)
        self.assertEqual(r.coupling_errors, 1)
        self.assertEqual(r.verdict, 0.0)
        # Wrong answer, mirrored perfectly.
        cw = compose_semantic(self.wrong, coupling="mirror",
                              certify=False)
        r2 = c.score(cw.ideal)
        self.assertEqual(r2.classification,
                         "semantic-wrong-coupling-ok")
        self.assertEqual(r2.decoded_text, "104")
        self.assertEqual(r2.coupling_errors, 0)
        self.assertGreater(r2.semantic_errors, 0)

    def test_tile_ideal_and_separation(self):
        c = compose_semantic(self.sem, coupling="tile",
                             repeats=(2, 2))
        self.assertTrue(c.task.unique)
        self.assertEqual(c.score(c.ideal).classification,
                         "correct-perfect")
        cw = compose_semantic(self.wrong, coupling="tile",
                              certify=False)
        r = c.score(cw.ideal)
        self.assertEqual(r.classification,
                         "semantic-wrong-coupling-ok")
        self.assertEqual(c.params.extra["copies"], 4)

    def test_plain_grid_string_scoring_and_leak(self):
        c = compose_semantic(self.sem, coupling="mirror")
        rows = plain_rows(self.sem, c.ideal)
        self.assertEqual(c.score("\n".join(rows)).verdict, 1.0)
        self.assertNotIn("105", c.prompt)
        for row in rows:
            if row.strip("."):
                self.assertNotIn(row, c.prompt)

    def test_glyph_mirror_with_dots(self):
        glyph = generate_glyph_task("ي", seed=1, scale=1)
        c = compose_semantic(glyph, coupling="mirror")
        self.assertTrue(c.task.unique)
        self.assertEqual(c.score(c.ideal).classification,
                         "correct-perfect")

    def test_bad_coupling_raises(self):
        with self.assertRaises(ValueError):
            compose_semantic(self.sem, coupling="diagonal")
        with self.assertRaises(ValueError):
            compose_semantic(self.sem, coupling="tile",
                             repeats=(1, 1))


class TestNested(unittest.TestCase):
    def setUp(self):
        self.sem = generate_arithmetic_task(47, 58, seed=1, scale=1)

    def test_rotate_and_alphabet_permutation(self):
        n = nested_semantic(self.sem, transforms=("rotate90",),
                            plain_symbol_map={"+": "#"})
        self.assertTrue(n.task.unique)
        self.assertEqual((n.task.width, n.task.height),
                         (self.sem.ideal.height,
                          self.sem.ideal.width))
        r = n.score(n.ideal)
        self.assertEqual(r.verdict, 1.0)
        self.assertEqual(r.classification, "correct-perfect")
        self.assertEqual(r.inverse_semantic_score, 1.0)
        self.assertIn("rotate", n.prompt)
        self.assertNotIn("105", n.prompt)
        self.assertEqual(n.params.permutation_count_P, 8)

    def test_transform_skipped_detected(self):
        n = nested_semantic(self.sem,
                            transforms=("reflect_vertical",),
                            plain_symbol_map={"+": "#"})
        skipped = Drawing.from_cells(
            self.sem.ideal.width, self.sem.ideal.height,
            [Block(b.x, b.y, b.color, "#")
             for b in self.sem.ideal.filled_cells()])
        r = n.score(skipped)
        self.assertEqual(r.classification, "transform-skipped")
        self.assertEqual(r.verdict, 0.0)
        self.assertTrue(r.skipped_transform)

    def test_wrong_answer_transform_consistent(self):
        wrong = generate_arithmetic_task(46, 58, seed=2, scale=1)
        n = nested_semantic(self.sem, transforms=("rotate180",))
        nw = nested_semantic(wrong, transforms=("rotate180",),
                             certify=False)
        r = n.score(nw.ideal)
        self.assertEqual(
            r.classification,
            "semantic-wrong-transform-consistent")
        self.assertEqual(r.decoded_text, "104")

    def test_transform_drawing_injective_and_count_preserved(self):
        a = transform_drawing(self.sem.ideal, ["rotate90"])
        wrong = generate_arithmetic_task(46, 58, seed=2, scale=1)
        b = transform_drawing(wrong.ideal, ["rotate90"])
        self.assertNotEqual(a, b)
        self.assertEqual(a.n_filled, self.sem.ideal.n_filled)
        back = transform_drawing(a, ["rotate270"])
        self.assertEqual(back, self.sem.ideal)
        with self.assertRaises(ValueError):
            transform_drawing(a, ["flip-diagonally-ish"])

    def test_non_injective_symbol_map_raises(self):
        glyph = generate_glyph_task("ي", seed=1, scale=1)
        with self.assertRaises(ValueError):
            nested_semantic(glyph, plain_symbol_map={"=": "#",
                                                     "-": "#"})


class TestBundle(unittest.TestCase):
    def test_bundle_breadth_families_and_all_pass(self):
        bundle = generate_bundle(k=9, seed=7, width=9, height=9)
        self.assertEqual(bundle.k, 9)
        self.assertEqual(bundle.params.breadth_k, 9)
        self.assertEqual(len(bundle.distinct_families), 9)
        self.assertEqual(set(bundle.families), set(BUNDLE_FAMILIES))
        self.assertTrue(all(i.task.unique for i in bundle.items))
        result = score_bundle(
            bundle, [i.task.ideal for i in bundle.items])
        self.assertTrue(result.all_pass)
        self.assertEqual(result.mean, 1.0)
        self.assertEqual(result.minimum, 1.0)
        self.assertEqual(result.stdev, 0.0)

    def test_bundle_fluctuation_with_one_failure(self):
        bundle = generate_bundle(k=9, seed=7, width=9, height=9)
        answers = [i.task.ideal for i in bundle.items]
        answers[0] = Drawing.empty(answers[0].width,
                                   answers[0].height)
        result = score_bundle(bundle, answers)
        self.assertFalse(result.all_pass)
        self.assertAlmostEqual(result.mean, 8 / 9)
        self.assertEqual(result.minimum, 0.0)
        self.assertGreater(result.stdev, 0.0)
        self.assertEqual(result.score_range, 1.0)
        self.assertEqual(result.k, 9)

    def test_bundle_deterministic_and_k_repeats_families(self):
        a = generate_bundle(k=12, seed=3, width=9, height=9)
        b = generate_bundle(k=12, seed=3, width=9, height=9)
        self.assertEqual(a.families, b.families)
        self.assertEqual([i.task.ideal for i in a.items],
                         [i.task.ideal for i in b.items])
        self.assertEqual(a.k, 12)
        with self.assertRaises(ValueError):
            score_bundle(a, [a.items[0].task.ideal])
        with self.assertRaises(ValueError):
            generate_bundle(k=0)

    def test_fluctuation_stats(self):
        stats = fluctuation_stats([1.0, 1.0, 0.0, 1.0])
        self.assertAlmostEqual(stats["mean"], 0.75)
        self.assertEqual(stats["minimum"], 0.0)
        self.assertGreater(stats["stdev"], 0.0)
        stable = fluctuation_stats([1.0, 1.0, 1.0])
        self.assertEqual(stable["stdev"], 0.0)

    def test_freshness_battery_distinct_lower_bound(self):
        report = estimate_freshness_battery(
            "symmetry", seeds=range(6), width=9, height=9)
        self.assertEqual(report["seeds_tried"], 6)
        self.assertGreaterEqual(report["distinct_ideals"], 5)
        self.assertEqual(report["freshness_lower_bound_N"],
                         report["distinct_ideals"])


class TestPriming(unittest.TestCase):
    def test_prime_task_decoy_wrong_scoring_unchanged(self):
        task = generate_propagation_task(
            seed=11, width=9, height=9, family="symmetry")
        primed = prime_task(task, seed=1)
        self.assertLess(primed.decoy_verdict, 1.0)
        self.assertGreater(primed.decoy_cell_distance, 0)
        self.assertEqual(primed.leak_issues, [])
        # Same rules/ideal: every drawing scores identically.
        self.assertEqual(primed.task.rules, task.rules)
        self.assertEqual(primed.task.ideal, task.ideal)
        for drawing in (task.ideal, primed.decoy,
                        Drawing.empty(task.width, task.height)):
            self.assertEqual(
                verify_drawing(primed.task, drawing).verdict,
                verify_drawing(task, drawing).verdict)
        self.assertIn("previous solver", primed.prompt)

    def test_prime_semantic_wrong_suggestion_no_leak(self):
        sem = generate_arithmetic_task(47, 58, seed=1, scale=1)
        primed = prime_semantic_task(sem, "104")
        self.assertIn("104", primed.prompt)
        self.assertNotIn("105", primed.prompt)
        self.assertEqual(primed.leak_issues, [])
        self.assertGreater(primed.wrong_answer_distance, 0)
        self.assertEqual(primed.semantic.ideal, sem.ideal)
        rows = plain_rows(sem, sem.ideal)
        result = primed.semantic.verify_semantic_answer(
            "\n".join(rows))
        self.assertEqual(result.classification, "correct-perfect")
        with self.assertRaises(ValueError):
            prime_semantic_task(sem, "105")


class TestSelfVerification(unittest.TestCase):
    def setUp(self):
        self.sem = generate_arithmetic_task(47, 58, seed=1, scale=1)

    def test_checksum_round_trip_and_consistency(self):
        checksum = checksum_of_drawing(self.sem.ideal)
        self.assertEqual(checksum.total_filled,
                         self.sem.ideal.n_filled)
        self.assertEqual(sum(checksum.row_counts),
                         checksum.total_filled)
        self.assertEqual(len(checksum.row_counts),
                         self.sem.ideal.height)
        result = score_checksum(self.sem.ideal, checksum)
        self.assertTrue(result.consistent)
        self.assertEqual(result.subscore, 1.0)

    def test_semantic_answer_with_checksum(self):
        rows = plain_rows(self.sem, self.sem.ideal)
        answer = "\n".join(rows) + "\n" + format_checksum(
            checksum_of_drawing(self.sem.ideal))
        result = verify_semantic_with_checksum(self.sem, answer)
        self.assertEqual(result.semantic.classification,
                         "correct-perfect")
        self.assertTrue(result.checksum.consistent)
        # Wrong claimed total: drawing verdict unchanged,
        # checksum subscore drops -- separate subscore.
        bad = answer.replace(
            f"COUNT {self.sem.ideal.n_filled}",
            f"COUNT {self.sem.ideal.n_filled - 1}")
        result2 = verify_semantic_with_checksum(self.sem, bad)
        self.assertEqual(result2.semantic.classification,
                         "correct-perfect")
        self.assertFalse(result2.checksum.consistent)
        self.assertLess(result2.checksum.subscore, 1.0)

    def test_parse_issues_reported_not_accepted(self):
        _lines, claimed, issues = parse_answer_with_checksum(
            "....\n....", height=2)
        self.assertIsNone(claimed)
        self.assertTrue(issues)
        result = score_checksum(self.sem.ideal, None, issues)
        self.assertFalse(result.consistent)
        self.assertEqual(result.subscore, 0.0)

    def test_single_cell_detection_measured_limits(self):
        report = measure_single_cell_detection(
            self.sem.ideal, swap_symbol="-")
        self.assertEqual(
            report["filled_to_empty"]["rate"], 1.0)
        self.assertEqual(
            report["empty_to_filled"]["rate"], 1.0)
        # Witness of the limit: symbol swaps keep every filled
        # count, so this checksum cannot catch them.
        self.assertEqual(report["symbol_swap"]["rate"], 0.0)
        self.assertGreater(report["symbol_swap"]["total"], 0)

    def test_compensating_flips_same_row_not_caught(self):
        # Move one filled cell within its row: row counts and
        # total unchanged, drawing different.
        ideal = self.sem.ideal
        victim = ideal.filled_cells()[0]
        empty_x = next(x for x in range(ideal.width)
                       if ideal.cells[victim.y][x] is None)
        moved = Drawing.from_cells(
            ideal.width, ideal.height,
            [b for b in ideal.filled_cells() if b is not victim]
            + [Block(x=empty_x, y=victim.y, color=victim.color,
                     symbol=victim.symbol)])
        self.assertNotEqual(moved, ideal)
        result = score_checksum(moved, checksum_of_drawing(ideal))
        self.assertTrue(result.consistent)  # the exact limit


class TestAuditSelection(unittest.TestCase):
    def test_select_by_audit_measured_gains(self):
        # 5x5 only: audit cost explodes above this (measured,
        # documented in engine.complexity).
        candidates = [
            generate_propagation_task(seed=11, width=5, height=5,
                                      family=fam)
            for fam in ("symmetry", "tiling", "pyramid")]
        self.assertTrue(all(c is not None for c in candidates))
        selection = select_by_audit(candidates, threshold=0.6)
        self.assertEqual(len(selection.gains), 3)
        for _id, gain, solves in selection.gains:
            self.assertGreaterEqual(gain, 0.0)
            self.assertLessEqual(gain, 1.0)
            self.assertFalse(solves)
        # Selected set: every gain below threshold, and the
        # measured after-mean is below the before-mean.
        selected_ids = {t.task_id for t in selection.selected}
        for task_id, gain, _s in selection.gains:
            if task_id in selected_ids:
                self.assertLess(gain, 0.6)
        self.assertLess(selection.after_mean_gain,
                        selection.before_mean_gain)
        self.assertEqual(selection.params.audit_gain,
                         selection.after_mean_gain)

    def test_audit_battery_and_empty_candidates(self):
        with self.assertRaises(ValueError):
            select_by_audit([], threshold=0.6)
        selection = audit_selected_battery(
            seed=0, threshold=0.99, families=("symmetry",),
            size=5, per_family=1)
        self.assertEqual(len(selection.gains), 1)


if __name__ == "__main__":
    unittest.main()
