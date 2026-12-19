"""Tests for engine.uniqueness: counter, freedom analysis, loop.

The key soundness check is the brute-force cross-check: the
pruned counter (reduced domain + freedom analysis) is compared
against a naive full-alphabet enumerator on small grids, where
the naive count is the ground truth. No mock data: the naive
enumerator is an independent implementation, not a recorded
answer.
"""

import itertools
import random
import unittest

from engine.blocks import Block, Drawing
from engine.rules import check_rules, find_witness
from engine.uniqueness import (
    check_uniqueness,
    check_uniqueness_expanded,
    enforce_uniqueness_expanded,
    expanded_alphabet,
    fresh_novel_symbol,
    rule_mentions_symbol,
    MAX_DISCRIMINATORS, MIN_FILLED_CELLS, MIN_RULES,
    check_uniqueness, count_solutions, difficulty_floor_ok,
    enforce_uniqueness, find_discriminator, find_discriminators,
    position_rule_fraction,
)
from tests.factories import ALPHABET, COLORS, rule


# ---------------------------------------------------------------------------
# Naive full-alphabet enumerator (ground truth on small grids)
# ---------------------------------------------------------------------------

def naive_solutions(rules, width, height, alphabet, colors):
    """Every real drawing satisfying all rules, by brute force
    over the full alphabet (empty + every colour x symbol)."""
    options = [None] + [(c, s) for c in colors for s in alphabet]
    out = []
    for combo in itertools.product(options, repeat=width * height):
        blocks = []
        for i, value in enumerate(combo):
            if value is None:
                continue
            x, y = i % width, i // width
            blocks.append(Block(x, y, value[0], value[1]))
        drawing = Drawing.from_cells(width, height, blocks)
        if all(r.satisfied for r in check_rules(rules, drawing)):
            out.append(drawing)
    return out


def mentioned_values(rules, alphabet, colors):
    """Colours/symbols named anywhere in the rule set (same
    notion the engine uses: direct values, comma lists, and
    ``color:``/``symbol:`` sides)."""
    mentioned_c, mentioned_s = set(), set()
    for r in rules:
        for _k, v in r.params:
            for piece in v.split(","):
                if piece in colors:
                    mentioned_c.add(piece)
                if piece in alphabet:
                    mentioned_s.add(piece)
                if piece.startswith("color:") and piece[6:] in colors:
                    mentioned_c.add(piece[6:])
                if piece.startswith("symbol:") and piece[7:] in alphabet:
                    mentioned_s.add(piece[7:])
    return mentioned_c, mentioned_s


def domain_map(drawing, rules, alphabet, colors):
    """Map a real drawing to its reduced-domain image:
    unmentioned attributes replaced by their representative
    (the first unmentioned value in the alphabet)."""
    mc, ms = mentioned_values(rules, alphabet, colors)
    rep_c = next((c for c in colors if c not in mc), None)
    rep_s = next((s for s in alphabet if s not in ms), None)
    blocks = []
    for b in drawing.filled_cells():
        c = b.color if b.color in mc else rep_c
        s = b.symbol if b.symbol in ms else rep_s
        blocks.append(Block(b.x, b.y, c, s))
    return Drawing.from_cells(drawing.width, drawing.height, blocks)


class TestCounterCrossCheck(unittest.TestCase):
    def test_counter_matches_naive_domain_count(self):
        # Random small rule sets on 2x2 / 2x3 grids: the pruned
        # counter's exact count must equal the number of DISTINCT
        # domain images of the naive real solutions.
        rng = random.Random(7)
        alphabet = ("*", "#")
        colors = ("red", "blue")
        pool = [
            rule("count", target="color", value="red", n="1", op="=="),
            rule("count", target="color", value="blue", n="1", op=">="),
            rule("count", target="symbol", value="#", n="2", op="<="),
            rule("percentage", target="color", value="red", p="50",
                 op=">="),
            rule("symmetry", axis="vertical"),
            rule("exclusion", x0="0", y0="0", x1="0", y1="0"),
        ]
        for trial in range(12):
            width, height = rng.choice([(2, 2), (2, 3), (3, 2)])
            rules = rng.sample(pool, rng.randint(1, 3))
            naive = naive_solutions(rules, width, height, alphabet,
                                    colors)
            domain_images = {domain_map(d, rules, alphabet, colors)
                             for d in naive}
            outcome = count_solutions(rules, width, height, alphabet,
                                      colors, cap=10 ** 6,
                                      node_budget=10 ** 6,
                                      time_budget_s=30.0)
            self.assertTrue(outcome.exhausted,
                            f"trial {trial}: counter did not exhaust")
            self.assertEqual(outcome.count, len(domain_images),
                             f"trial {trial}: rules="
                             f"{[r.kind for r in rules]} naive-domain="
                             f"{len(domain_images)} counter={outcome.count}")

    def test_check_uniqueness_matches_naive(self):
        # check_uniqueness's verdict must match the naive real
        # count: unique iff exactly one real solution exists.
        rng = random.Random(11)
        alphabet = ("*", "#")
        colors = ("red", "blue")
        pool = [
            rule("count", target="color", value="red", n="1", op="=="),
            rule("count", target="symbol", value="#", n="1", op="=="),
            rule("symmetry", axis="vertical"),
            rule("exclusion", x0="0", y0="0", x1="0", y1="0"),
            rule("tiling", period_x="2", period_y="2"),
        ]
        checked = 0
        for trial in range(30):
            width, height = rng.choice([(2, 2), (2, 3)])
            rules = rng.sample(pool, rng.randint(1, 3))
            ideal = find_witness(rules, width, height, alphabet,
                                 colors)
            if ideal is None:
                continue  # infeasible rule set: nothing to check
            naive = naive_solutions(rules, width, height, alphabet,
                                    colors)
            report = check_uniqueness(rules, ideal, width, height,
                                      alphabet, colors)
            self.assertEqual(report.unique, len(naive) == 1,
                             f"trial {trial}: naive={len(naive)} "
                             f"report={report.unique} "
                             f"method={report.method} "
                             f"rules={[r.kind for r in rules]}")
            checked += 1
        self.assertGreaterEqual(checked, 10)


class TestCapSemantics(unittest.TestCase):
    def test_cap_hit_is_a_lower_bound_not_exact(self):
        # A loose rule set on 3x3: cap=2 must report count 2 with
        # exhausted=False (the count is "at least 2", not exact).
        rules = [rule("count", target="color", value="red", n="1",
                      op=">=")]
        outcome = count_solutions(rules, 3, 3, ("*", "#"),
                                  ("red", "blue"), cap=2)
        self.assertEqual(outcome.count, 2)
        self.assertFalse(outcome.exhausted)

    def test_exact_count_when_space_exhausted(self):
        # count red == 0 and count blue == 0 on 2x2: the only
        # solution is the empty drawing (1 solution, exact).
        rules = [rule("count", target="color", value="red", n="0",
                      op="=="),
                 rule("count", target="color", value="blue", n="0",
                      op="==")]
        outcome = count_solutions(rules, 2, 2, ("*", "#"),
                                  ("red", "blue"), cap=2)
        self.assertEqual(outcome.count, 1)
        self.assertTrue(outcome.exhausted)


class TestFreedomAnalysis(unittest.TestCase):
    def test_freedom_witness_found(self):
        # One domain solution, but the ideal holds an unmentioned
        # colour with alternatives: a second real drawing exists.
        # Pin the drawing by counts of mentioned values, leaving
        # one cell's colour free but unmentioned.
        rules = [rule("count", target="symbol", value="#", n="1",
                      op="=="),
                 rule("count", target="symbol", value="*", n="0",
                      op="==")]
        ideal = Drawing.from_cells(2, 2, [Block(0, 0, "red", "#")])
        # '#' is mentioned; red is not. Unmentioned colours are
        # red/blue/green/yellow -- swapping red->blue keeps every
        # rule (counts are on symbols only).
        report = check_uniqueness(rules, ideal, 2, 2,
                                  ("*", "#"),
                                  ("red", "blue", "green", "yellow"))
        self.assertFalse(report.unique)
        self.assertEqual(report.method, "not-unique")
        self.assertIsNotNone(report.second_solution)
        self.assertNotEqual(report.second_solution, ideal)

    def test_freedom_orbit_respects_symmetry_and_tiling(self):
        # REGRESSION: the freedom witness used to swap a single
        # cell, which broke symmetry/tiling and raised
        # AssertionError (seed 15, 3x11, symmetry=both + tiling).
        # Corners share one orbit; swapping must move them all.
        ideal = Drawing.from_cells(3, 3, [
            Block(0, 0, "blue", "#"), Block(2, 0, "blue", "#"),
            Block(0, 2, "blue", "#"), Block(2, 2, "blue", "#"),
            Block(1, 1, "green", "*"),
        ])
        rules = [
            rule("symmetry", axis="both"),
            rule("tiling", period_x="2", period_y="2"),
            rule("adjacency_ban", first="color:green",
                 second="color:green", direction="right", radius="1"),
        ]
        # Must not raise; the freedom witness (blue is
        # unmentioned) makes it non-unique.
        report = check_uniqueness(rules, ideal, 3, 3,
                                  ("*", "#"),
                                  ("red", "blue", "green", "yellow"))
        self.assertFalse(report.unique)
        self.assertIsNotNone(report.second_solution)
        # The witness keeps symmetry and tiling.
        from engine.rules import check_rules as _cr
        self.assertTrue(all(r.satisfied for r in
                            _cr(rules, report.second_solution)))


class TestLoop(unittest.TestCase):
    def test_loop_makes_small_task_unique_or_honest(self):
        from engine.drawing import generate_task
        task = generate_task(seed=1, width=3, height=3)
        if task.unique:
            self.assertEqual(task.uniqueness_method, "exhaustive")
            self.assertLess(task.position_rule_fraction, 0.5)
        else:
            self.assertIn(task.uniqueness_method,
                          ("not-unique", "unproven"))
            self.assertTrue(task.uniqueness_detail)

    def test_loop_never_exceeds_discriminator_budget(self):
        from engine.drawing import generate_task
        task = generate_task(seed=100, width=5, height=5)
        # Rule count = base (2..4) + added (<= MAX) + floor repairs.
        self.assertLessEqual(len(task.rules), 4 + MAX_DISCRIMINATORS + 4)

    def test_discriminator_admits_ideal_excludes_other(self):
        from tests.factories import drawing_3x3_cross
        ideal = drawing_3x3_cross()
        other = Drawing.from_cells(3, 3, [
            Block(1, 0, "blue", "#"),
            Block(0, 1, "red", "#"),
            Block(1, 1, "blue", "+"),
            Block(2, 1, "red", "#"),
            Block(1, 2, "red", "#"),
        ])
        existing = [rule("count", target="color", value="red", n="4",
                         op="==")]
        disc = find_discriminator(ideal, other, existing, 3, 3,
                                  ("*", "#", "+"),
                                  ("red", "blue", "green", "yellow"))
        self.assertIsNotNone(disc)
        self.assertTrue(check_rules([disc], ideal)[0].satisfied)
        self.assertFalse(check_rules([disc], other)[0].satisfied)

    def test_find_discriminators_ranked_position_last(self):
        from tests.factories import drawing_3x3_cross
        ideal = drawing_3x3_cross()
        other = Drawing.from_cells(3, 3, [
            Block(0, 0, "red", "#"),
            Block(0, 1, "red", "#"),
            Block(1, 1, "blue", "+"),
            Block(2, 1, "red", "#"),
            Block(1, 2, "red", "#"),
        ])
        cands = find_discriminators(ideal, other, [], 3, 3,
                                    ("*", "#", "+"),
                                    ("red", "blue", "green", "yellow"))
        self.assertTrue(cands)
        kinds = [c.kind for c in cands]
        # If a position rule is offered, no global rule may come
        # after it: position is the last resort.
        if "position" in kinds:
            self.assertEqual(kinds[-1], "position")


class TestPinningAndFloor(unittest.TestCase):
    def test_position_rule_fraction(self):
        rules = [rule("count", target="color", value="red", n="1",
                      op="=="),
                 rule("position", x="0", y="0", color="red",
                      symbol="#")]
        self.assertEqual(position_rule_fraction(rules), 0.5)
        self.assertEqual(position_rule_fraction([]), 0.0)

    def test_difficulty_floor_constants(self):
        self.assertEqual(MIN_RULES, 2)
        self.assertEqual(MIN_FILLED_CELLS, 3)

    def test_difficulty_floor_ok_on_generated_task(self):
        from engine.drawing import generate_task
        for seed in range(5):
            task = generate_task(seed=seed, width=4, height=4)
            ok, reason, n_checked, failing = difficulty_floor_ok(task)
            self.assertTrue(ok, f"seed {seed}: {reason}")
            self.assertGreaterEqual(len(task.rules), MIN_RULES)
            self.assertGreaterEqual(task.ideal.n_filled,
                                    MIN_FILLED_CELLS)


class TestExpandedUnconstrainedDomain(unittest.TestCase):
    """Unconstrained mode: any symbol may be used, so uniqueness
    must be decided over palette + mentioned + one fresh
    representative, not the palette alone (2026-12-18 witness:
    swapping the ideal's D for a novel symbol satisfied every
    rule while the task claimed unique)."""

    def _witness(self):
        ideal = Drawing.from_cells(2, 1, [Block(0, 0, "red", "D"),
                                          Block(1, 0, "red", "D")])
        rules = [rule("count", target="color", value="red", n="2",
                      op="=="),
                 rule("count", target="color", value="blue", n="0",
                      op="==")]
        return ideal, rules

    def test_palette_unique_but_expanded_not_unique(self):
        ideal, rules = self._witness()
        self.assertTrue(check_uniqueness(
            rules, ideal, 2, 1, ["D"], ["red", "blue"]).unique)
        expanded = check_uniqueness_expanded(
            rules, ideal, 2, 1, ["D"], ["red", "blue"])
        self.assertFalse(expanded.unique)
        self.assertEqual(expanded.method, "not-unique")
        self.assertTrue(any(b.symbol != "D" for b in
                            expanded.second_solution.filled_cells()))

    def test_expanded_loop_repairs_without_mentioning_fresh(self):
        ideal, rules = self._witness()
        final_rules, report = enforce_uniqueness_expanded(
            rules, ideal, 2, 1, ["D"], ["red", "blue"])
        self.assertTrue(report.unique, report.detail)
        self.assertIn("expanded", report.detail)
        representative = fresh_novel_symbol(["D"], rules)
        self.assertFalse(any(rule_mentions_symbol(r, representative)
                             for r in final_rules))
        self.assertTrue(check_uniqueness_expanded(
            final_rules, ideal, 2, 1, ["D"], ["red", "blue"]).unique)
        # A second, different novel symbol is excluded too.
        self.assertTrue(check_uniqueness(
            final_rules, ideal, 2, 1, ["D", "\u00a7", "\u00b6"],
            ["red", "blue"]).unique)

    def test_fresh_novel_symbol_skips_palette_and_mentions(self):
        rules = [rule("count", target="symbol", value="\u00b6",
                      n="0", op="==")]
        self.assertEqual(
            fresh_novel_symbol(["\u00a7", "*"], rules), "\u2020")
        self.assertEqual(
            expanded_alphabet(["\u00a7", "*"], rules),
            ["\u00a7", "*", "\u00b6", "\u2020"])


if __name__ == "__main__":
    unittest.main()
