"""Tests for engine.held_out: schema-disjoint held-out families
and the measured premise X (Round 5).

The held-out total is a MEASURED number: a solver is run on
both families and its verdict-sums are compared. The
memorized-schema solver below is a test double that returns a
memorized ideal drawing when the task's schema matches an
issued schema and an empty drawing otherwise -- exactly the
solver the held-out family is designed to catch.
"""

import unittest

from engine.blocks import Drawing
from engine.held_out import (
    HELD_OUT_FAMILY_SPEC,
    ISSUED_FAMILY_SPEC,
    build_held_out_pair,
    families_schema_disjoint,
    measure_held_out,
    measure_held_out_pair,
    measure_held_out_repeated,
    repeated_exam_stats,
    schemas_disjoint,
    task_schema,
)
from engine.shortcut_audit import relabel_task
from engine.verify import verify_drawing
from tests.factories import task_3x3_cross, task_5x5_cross_mercury


def _rule_free_task():
    """A degenerate task with NO rules (Round 7, §R30): its
    schema is empty in the rule-kind component, so it is
    'disjoint' with everything -- the Lean hole
    (red6_schema_disjoint_shared_empty_task) is exactly this
    task sitting in both families. It must never enter a run."""
    from engine.program import Task
    return Task(
        task_id="RULE-FREE", seed=0, width=3, height=3,
        shape_kind="cross", symbol_mode="constrained",
        allowed_symbols=("-", "*"), allowed_colors=("red", "blue"),
        rules=(), ideal=Drawing.empty(3, 3),
        description="", prompt="")


def _ideal_solver(task):
    return task.ideal


def _empty_solver(task):
    return Drawing.empty(task.width, task.height)


class TestSchema(unittest.TestCase):
    def test_task_schema_components(self):
        schema = task_schema(task_3x3_cross())
        self.assertEqual(schema[0], "cross")
        self.assertEqual(schema[1], frozenset({"count"}))
        self.assertEqual(schema[2], frozenset(("-", "*", "#", "+")))
        self.assertEqual(
            schema[3], frozenset(("red", "blue", "green", "yellow")))

    def test_same_shape_overlapping_alphabets_not_disjoint(self):
        # Mercury cross vs 3x3 cross: same shape family and
        # overlapping alphabets -- not disjoint, even though
        # the rule kinds differ.
        self.assertFalse(schemas_disjoint(
            task_schema(task_3x3_cross()),
            task_schema(task_5x5_cross_mercury())))

    def test_relabelled_task_is_not_schema_disjoint(self):
        # Relabelling permutes labels: same shape, same rule
        # kinds, same alphabet SETS -- so a relabelled task is
        # NOT a held-out task for the original. Schema
        # disjointness is strictly stronger than relabelling.
        task = task_3x3_cross()
        variant = relabel_task(task, seed=7)
        self.assertFalse(schemas_disjoint(
            task_schema(task), task_schema(variant)))

    def test_specs_are_disjoint(self):
        # The two family specifications aim at disjoint
        # schemas (shape, kinds, symbols, colours all differ).
        from engine.held_out import _family_schema
        self.assertTrue(schemas_disjoint(
            _family_schema(ISSUED_FAMILY_SPEC),
            _family_schema(HELD_OUT_FAMILY_SPEC)))

    def test_families_schema_disjoint_empty_family(self):
        self.assertTrue(families_schema_disjoint([], [task_3x3_cross()]))
        self.assertTrue(families_schema_disjoint([task_3x3_cross()], []))


class TestBuildHeldOutPair(unittest.TestCase):
    def test_pair_is_schema_disjoint_by_construction(self):
        issued, held = build_held_out_pair(
            n_issued=2, n_held_out=2, seed=5)
        self.assertEqual(len(issued), 2)
        self.assertEqual(len(held), 2)
        self.assertTrue(families_schema_disjoint(issued, held))
        # And disjointness holds pairwise, not just on average.
        for a in issued:
            for b in held:
                self.assertTrue(
                    schemas_disjoint(task_schema(a), task_schema(b)),
                    f"{a.task_id} vs {b.task_id}")

    def test_pair_tasks_are_real_and_ideals_verify(self):
        issued, held = build_held_out_pair(
            n_issued=2, n_held_out=2, seed=5)
        for task in issued + held:
            self.assertEqual(
                verify_drawing(task, task.ideal).verdict, 1.0)

    def test_held_out_family_is_not_vacuously_solvable(self):
        # Round 5 finding: the first held-out specification
        # (symmetry/tiling) was satisfied by the EMPTY drawing,
        # so doing nothing scored 2/2 held-out. The landed
        # specification (tiling/equal-division) must fail the
        # empty drawing on every held-out task.
        # Round 7: equal lengths enforced (§R30) -- 2 issued,
        # 2 held-out; the test only reads the held-out family.
        _, held = build_held_out_pair(
            n_issued=2, n_held_out=2, seed=5)
        for task in held:
            result = verify_drawing(
                task, Drawing.empty(task.width, task.height))
            self.assertEqual(result.verdict, 0.0,
                             f"empty drawing solves held-out {task.task_id}")

    def test_impossible_pair_raises_instead_of_faking(self):
        # Identical specifications can never be disjoint: the
        # build must raise RuntimeError, never return a
        # silently non-disjoint pair.
        with self.assertRaises(RuntimeError):
            build_held_out_pair(
                n_issued=1, n_held_out=1, seed=5, max_attempts=3,
                issued_spec=dict(ISSUED_FAMILY_SPEC),
                held_out_spec=dict(ISSUED_FAMILY_SPEC))

    def test_empty_family_size_rejected(self):
        with self.assertRaises(ValueError):
            build_held_out_pair(n_issued=0, n_held_out=1, seed=5)

    def test_unequal_family_sizes_rejected(self):
        # Round 7, §R30 (red6_hH_hX_iff_hcover_needs_hlen):
        # the Lean biconditional hH+hX ⟺ hcover needs EQUAL
        # lengths (hlen). The builder enforces it by raising,
        # not padding -- padding would fabricate tasks.
        with self.assertRaises(ValueError):
            build_held_out_pair(n_issued=2, n_held_out=3, seed=5)
        with self.assertRaises(ValueError):
            build_held_out_pair(n_issued=3, n_held_out=2, seed=5)

    def test_built_pairs_have_no_rule_free_tasks(self):
        # Round 7, §R30: a rule-free task has empty schema and
        # is "disjoint" with everything -- degenerate, so the
        # builder never returns one in either family.
        issued, held = build_held_out_pair(
            n_issued=2, n_held_out=2, seed=5)
        for task in issued + held:
            self.assertGreater(len(task.rules), 0)


class TestMeasureHeldOut(unittest.TestCase):
    def setUp(self):
        self.issued, self.held = build_held_out_pair(
            n_issued=2, n_held_out=2, seed=5)

    def test_ideal_solver_spec_zero_and_x_holds(self):
        # A solver that solves everything has no issued
        # advantage: spec 0, X holds, both totals equal.
        m = measure_held_out(_ideal_solver, self.issued, self.held)
        self.assertEqual(m.issued_total, 2.0)
        self.assertEqual(m.held_out_total, 2.0)
        self.assertEqual(m.measured_spec, 0.0)
        self.assertTrue(m.schema_disjoint)
        self.assertTrue(m.x_holds)
        self.assertEqual(m.errors, ())
        # X is computed from the measured totals, not assumed:
        # it is exactly 0 <= spec <= audit-gain total.
        self.assertEqual(
            m.x_holds, 0.0 <= m.measured_spec <= m.audit_gain_total)

    def test_empty_solver_scores_zero_on_both_families(self):
        m = measure_held_out(_empty_solver, self.issued, self.held)
        self.assertEqual(m.issued_total, 0.0)
        self.assertEqual(m.held_out_total, 0.0)
        self.assertEqual(m.measured_spec, 0.0)
        self.assertTrue(m.x_holds)

    def test_memorized_schema_solver_is_detected(self):
        # The memorized-schema solver returns the first issued
        # task's ideal whenever the schema matches an issued
        # schema, and an empty drawing otherwise. It solves
        # exactly the one task it memorized, nothing held-out:
        # the measurement exposes the gap (issued 1, held 0,
        # spec 1) instead of hiding it behind the issued total.
        memorized_ideal = self.issued[0].ideal
        issued_schema = task_schema(self.issued[0])

        def memo_solver(task):
            if task_schema(task) == issued_schema:
                return memorized_ideal
            return Drawing.empty(task.width, task.height)

        m = measure_held_out(memo_solver, self.issued, self.held)
        self.assertEqual(m.issued_total, 1.0)
        self.assertEqual(m.held_out_total, 0.0)
        self.assertEqual(m.measured_spec, 1.0)
        self.assertTrue(m.schema_disjoint)
        self.assertEqual(
            m.x_holds, 0.0 <= m.measured_spec <= m.audit_gain_total)

    def test_solver_failure_is_recorded_not_faked(self):
        def bad_solver(task):
            if task is self.issued[0]:
                raise RuntimeError("boom")
            return task.ideal

        m = measure_held_out(bad_solver, self.issued, self.held)
        self.assertEqual(m.issued_scores, (0.0, 1.0))
        self.assertEqual(m.issued_total, 1.0)
        self.assertEqual(len(m.errors), 1)
        self.assertIn("boom", m.errors[0])
        self.assertIn(self.issued[0].task_id, m.errors[0])

    def test_empty_family_raises(self):
        with self.assertRaises(ValueError):
            measure_held_out(_ideal_solver, [], self.held)
        with self.assertRaises(ValueError):
            measure_held_out(_ideal_solver, self.issued, [])

    def test_unequal_lengths_raise(self):
        # Round 7, §R30: the Lean biconditional needs hlen,
        # so a run with unequal families is refused, not
        # measured. (The Round 6 test suite itself had such a
        # call -- held_out=[a] against issued=[a, b] in
        # test_shortcut_audit -- now fixed there.)
        with self.assertRaises(ValueError):
            measure_held_out(_ideal_solver, self.issued,
                             self.held[:1])
        with self.assertRaises(ValueError):
            measure_held_out(_ideal_solver, self.issued[:1],
                             self.held)

    def test_rule_free_task_rejected(self):
        # Round 7, §R30 (red6_schema_disjoint_shared_empty_task):
        # a rule-free task in EITHER family is refused -- it
        # would sit in both schema-disjoint families at once.
        with self.assertRaises(ValueError):
            measure_held_out(_ideal_solver,
                             self.issued + [_rule_free_task()],
                             self.held + [self.held[0]])
        with self.assertRaises(ValueError):
            measure_held_out(_ideal_solver, self.issued,
                             [self.held[0], _rule_free_task()])

    def test_measure_held_out_pair_convenience(self):
        m, issued, held = measure_held_out_pair(
            _ideal_solver, n_issued=2, n_held_out=2, seed=5)
        self.assertEqual(m.issued_total, 2.0)
        self.assertEqual(m.held_out_total, 2.0)
        self.assertTrue(m.x_holds)
        self.assertTrue(families_schema_disjoint(issued, held))


def _parity_solver(task):
    """A deterministic VARYING test double: solves tasks whose
    hex id digits are even, empties the rest -- so held-out
    totals vary across exams (the statistics then have something
    to measure), with no randomness of its own."""
    try:
        n = int(task.task_id[1:7], 16)
    except ValueError:
        n = 0
    if n % 2 == 0:
        return task.ideal
    return Drawing.empty(task.width, task.height)


class TestRepeatedExamStats(unittest.TestCase):
    """Round 7 -- the pure statistics the Lean fluctuation
    bound needs (lean/Fluctuation.lean: flMean, flVar,
    flLuckBound, flMeanVar), computed from measured values
    only. Population variance (divided by n), matching Lean's
    flVar exactly."""

    def test_mean_variance_on_synthetic_input(self):
        stats = repeated_exam_stats([0.0, 2.0, 4.0])
        self.assertEqual(stats["n"], 3)
        self.assertAlmostEqual(stats["mean"], 2.0)
        # Population variance: ((0-2)^2 + 0 + (4-2)^2) / 3 = 8/3.
        self.assertAlmostEqual(stats["variance"], 8 / 3)
        # Standard error sqrt(σ²/n) = sqrt(8/9); luck bound
        # σ²/(n·δ²) = (8/3)/3 = 8/9 at delta=1.0.
        self.assertAlmostEqual(stats["std_error"], (8 / 9) ** 0.5)
        self.assertAlmostEqual(stats["luck_bound"], 8 / 9)

    def test_luck_bound_scales_with_delta(self):
        stats = repeated_exam_stats([0.0, 2.0, 4.0], delta=2.0)
        # (8/3) / (3 · 2²) = 2/9: a wider deviation threshold
        # lowers the bound by δ².
        self.assertAlmostEqual(stats["luck_bound"], 2 / 9)

    def test_bound_halves_when_n_doubles_at_fixed_spread(self):
        # The 1/n scaling (Lean fl_luck_bound_anti_n): the same
        # per-exam spread over twice as many exams halves the
        # luck bound; the standard error falls by 1/√2.
        two = repeated_exam_stats([0.0, 4.0])
        four = repeated_exam_stats([0.0, 4.0, 0.0, 4.0])
        self.assertAlmostEqual(two["variance"], 4.0)
        self.assertAlmostEqual(four["variance"], 4.0)
        self.assertAlmostEqual(two["luck_bound"], 2.0)
        self.assertAlmostEqual(four["luck_bound"], 1.0)
        self.assertAlmostEqual(four["std_error"],
                               two["std_error"] / (2 ** 0.5))

    def test_n_one_degenerates_honestly(self):
        # A single exam has variance 0 -- but NO standard error
        # and NO luck bound: n=1 is not a fluctuation
        # measurement, and a luck bound of 0.0 would claim zero
        # luck. The function says so with None, not 0.0.
        stats = repeated_exam_stats([2.0])
        self.assertEqual(stats["n"], 1)
        self.assertAlmostEqual(stats["mean"], 2.0)
        self.assertAlmostEqual(stats["variance"], 0.0)
        self.assertIsNone(stats["std_error"])
        self.assertIsNone(stats["luck_bound"])

    def test_empty_and_bad_delta_raise(self):
        with self.assertRaises(ValueError):
            repeated_exam_stats([])
        with self.assertRaises(ValueError):
            repeated_exam_stats([1.0, 2.0], delta=0.0)
        with self.assertRaises(ValueError):
            repeated_exam_stats([1.0, 2.0], delta=-1.0)


class TestMeasureHeldOutRepeated(unittest.TestCase):
    """Round 7 -- Mohamed's repeated-exam + fluctuation
    measurement, on real exams through the real builder and
    measurer. The output must carry n and the per-exam values;
    no unmeasured bound is ever presented as measured."""

    def test_repeated_measurement_is_deterministic(self):
        # Same seed set, same solver: the same exams, the same
        # numbers -- a fixed seed set reproduces the measurement.
        first = measure_held_out_repeated(
            _ideal_solver, n=2, seed=11)
        second = measure_held_out_repeated(
            _ideal_solver, n=2, seed=11)
        self.assertEqual(first.to_dict(), second.to_dict())
        self.assertEqual(first.n, 2)
        self.assertEqual(len(first.seeds), 2)
        self.assertNotEqual(first.seeds[0], first.seeds[1])
        self.assertEqual(first.held_out_totals, (2.0, 2.0))
        self.assertAlmostEqual(first.mean_held_out, 2.0)
        self.assertAlmostEqual(first.variance_held_out, 0.0)

    def test_per_exam_freshness_is_recorded(self):
        # hInd is empirical, but checkable: every exam records
        # its fresh seed and whether its families were
        # schema-disjoint, so the independence claim rests on
        # output a reader can verify.
        m = measure_held_out_repeated(_ideal_solver, n=3, seed=11)
        d = m.to_dict()
        self.assertEqual(d["n"], 3)
        self.assertEqual(len(set(d["seeds"])), 3)
        self.assertEqual(len(d["exams"]), 3)
        for exam in d["exams"]:
            self.assertTrue(exam["schema_disjoint"])
            self.assertEqual(exam["issued_n"], exam["held_out_n"])
        self.assertTrue(m.fluctuation_measured)

    def test_real_statistics_match_recomputed_values(self):
        # The mean/variance on real exams equal the same
        # statistics recomputed from the returned per-exam
        # totals in the test -- the math is checked on real
        # data, not only on synthetic input.
        m = measure_held_out_repeated(
            _parity_solver, n=3, seed=11)
        totals = list(m.held_out_totals)
        self.assertEqual(len(totals), 3)
        mean = sum(totals) / 3
        variance = sum((v - mean) ** 2 for v in totals) / 3
        self.assertAlmostEqual(m.mean_held_out, mean)
        self.assertAlmostEqual(m.variance_held_out, variance)
        self.assertAlmostEqual(
            m.std_error_held_out, (variance / 3) ** 0.5)
        self.assertAlmostEqual(
            m.luck_bound, variance / (3 * 1.0 ** 2))
        self.assertTrue(m.fluctuation_measured)

    def test_n_one_is_not_a_fluctuation_measurement(self):
        # n=1 degenerates honestly: variance 0, standard error
        # and luck bound None, flagged NOT a fluctuation
        # measurement -- a single exam cannot measure
        # fluctuation, and the function never presents it as one.
        m = measure_held_out_repeated(_ideal_solver, n=1, seed=11)
        self.assertEqual(m.n, 1)
        self.assertEqual(m.held_out_totals, (2.0,))
        self.assertAlmostEqual(m.variance_held_out, 0.0)
        self.assertIsNone(m.std_error_held_out)
        self.assertIsNone(m.luck_bound)
        self.assertFalse(m.fluctuation_measured)

    def test_n_zero_and_bad_delta_raise(self):
        with self.assertRaises(ValueError):
            measure_held_out_repeated(_ideal_solver, n=0, seed=11)
        with self.assertRaises(ValueError):
            measure_held_out_repeated(
                _ideal_solver, n=2, seed=11, delta=0.0)


class TestDefinitionalReadingRejected(unittest.TestCase):
    """Round 8 -- the definitional reading is REJECTED and
    must never reappear in engine documentation. Manager's
    binding Round 5 decision (recorded in Lean
    ``Bridge.lean`` / ``AuditConditional.lean``): defining L
    as the held-out total redefines the goalpost; hH stays an
    EXPLICIT NAMED PREMISE and the transfer question stays
    empirical. Round 7 found the rejected reading reintroduced
    in ``engine/held_out.py:146`` ("identification is
    DEFINITIONAL") and in the design doc's §10a. This test
    scans every engine source file and the design document
    for the AFFIRMATIVE forms of the reading and fails if any
    reappears. Mentions that RECORD the rejection (Lean
    headers, the loop log's history, the "is REJECTED"
    sentences) are not affirmative and are not scanned here
    for the bare formula -- the patterns below match only
    the reading stated as if it stood. (The pattern strings
    themselves appear in THIS test file by design; the scan
    covers engine/ and the design doc, not tests/.)"""

    # Affirmative forms of the rejected reading: the
    # identification stated as a definition, or the held-out
    # total called a latent level.
    _ENGINE_FORBIDDEN = (
        r"identification is DEFINITIONAL",
        r"DEFINITIONAL \(L :=",
        r"L := held-out total",
        r"measured latent level L",
    )
    # The design doc legitimately records the rejection with
    # the formula quoted ("the definitional reading ... is
    # REJECTED"), so only the affirmative phrasings are
    # forbidden there.
    _DOC_FORBIDDEN = (
        r"is DEFINITIONAL",
        r"DEFINITIONAL \(L :=",
        r"measured latent level L",
    )

    def test_no_affirmative_definitional_reading_in_engine(self):
        import re
        from pathlib import Path
        root = Path(__file__).resolve().parents[1]
        engine_files = sorted((root / "engine").glob("*.py"))
        self.assertTrue(engine_files)
        for path in engine_files:
            text = path.read_text(encoding="utf-8")
            for pattern in self._ENGINE_FORBIDDEN:
                self.assertIsNone(
                    re.search(pattern, text),
                    f"{path.name} reintroduces the rejected "
                    f"definitional reading (pattern {pattern!r})")

    def test_no_affirmative_definitional_reading_in_design_doc(self):
        import re
        from pathlib import Path
        root = Path(__file__).resolve().parents[1]
        doc = root / "research" / "radical-engine-design.md"
        text = doc.read_text(encoding="utf-8")
        for pattern in self._DOC_FORBIDDEN:
            self.assertIsNone(
                re.search(pattern, text),
                "radical-engine-design.md reintroduces the "
                f"rejected definitional reading (pattern {pattern!r})")

    def test_held_out_docstring_states_hH_as_named_premise(self):
        import engine.held_out as held_out
        doc = held_out.__doc__
        self.assertIn("EXPLICIT NAMED PREMISE", doc)
        self.assertIn("REJECTED", doc)
        self.assertIn("hH", doc)
        # The rejection, not the reading, is what the
        # docstring states: "the definitional reading is
        # REJECTED", never as a definition.
        self.assertNotIn("DEFINITIONAL (L", doc)


class TestFluctuationMeaning(unittest.TestCase):
    """Round 8 -- the fluctuation measurement means VARIANCE,
    not luck (red R37n/R37o). The engine has no luck list and
    does not discharge ``hInd``; no Lean interface theorem
    connects this output to ``fl_mean_luck_bound``. A constant
    scorer's bound reads 0.0 because its variance is 0 --
    while ``hInd`` is FALSE for a constant-100 scorer -- so a
    zero bound states zero dispersion, not zero luck."""

    def test_constant_scorer_bound_zero_is_variance_not_luck(self):
        # Constant per-exam totals: variance 0, bound 0.0 --
        # the R37o arithmetic (flLuckBound 0 n δ = 0). The
        # test asserts the number AND the meaning: the bound
        # is the variance formula's value, and the docstrings
        # say so instead of presenting it as measured luck.
        stats = repeated_exam_stats([2.0, 2.0, 2.0, 2.0, 2.0])
        self.assertAlmostEqual(stats["variance"], 0.0)
        self.assertAlmostEqual(stats["luck_bound"], 0.0)
        self.assertAlmostEqual(stats["std_error"], 0.0)

    def test_constant_real_measurement_reads_zero_bound(self):
        # The ideal solver is constant on the repeated exams
        # (2/2 held-out every exam): variance 0, luck bound
        # 0.0 -- a zero bound on a real run, which must still
        # not be read as "zero luck".
        m = measure_held_out_repeated(_ideal_solver, n=2, seed=11)
        self.assertEqual(m.held_out_totals, (2.0, 2.0))
        self.assertAlmostEqual(m.variance_held_out, 0.0)
        self.assertAlmostEqual(m.luck_bound, 0.0)

    def test_docstrings_state_variance_not_luck(self):
        import engine.held_out as held_out
        self.assertIn("VARIANCE statistic", held_out.__doc__)
        self.assertIn("cannot discharge", held_out.__doc__)
        self.assertIn("hInd", held_out.__doc__)
        self.assertIn("VARIANCE",
                      held_out.repeated_exam_stats.__doc__)
        self.assertIn("VARIANCE",
                      held_out.measure_held_out_repeated.__doc__)


if __name__ == "__main__":
    unittest.main()
