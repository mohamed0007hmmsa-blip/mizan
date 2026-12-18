"""Tests for construction-based uniqueness by deterministic forced
propagation (``engine.propagate``).

CONTRACT (engine worker must implement exactly this; if any name,
signature, or field differs on import, these tests fail at import
time -- that is the signal, not something to adapt around):

* ``from engine.propagate import propagate, prove_unique, \\
  PropagationResult``
* ``propagate(rules, width, height, colors, symbols)`` ->
  ``PropagationResult`` with fields ``status`` ("proven" |
  "stalled" | "contradiction"), ``assignment`` (Optional[Drawing]),
  ``steps`` (List[str]), ``n_steps`` (int), ``cells_forced`` (int),
  ``cells_total`` (int).
* ``prove_unique(rules, ideal, width, height, colors, symbols)`` ->
  ``PropagationResult``; "proven" only if the fixpoint assigns
  every cell AND the reconstruction satisfies all rules AND equals
  the ideal.
* ``from engine.drawing import generate_propagation_task`` --
  ``generate_propagation_task(seed, width, height, ...) -> Task``
  (or None if no attempt forces); on success the Task has
  ``unique=True`` and ``uniqueness_method="propagation"``.
  A propagation task is an ordinary ``Task``; only the uniqueness
  verdict's provenance changes.
* Text-presentability (Mohamed, 2026-12-10): the engine measures
  language models TEXTUALLY -- the puzzles are the instrument,
  not the product. Large propagation tasks must stay fully
  text-presentable and text-scorable with no format change
  (prompt renders, description round-trips, ideal text answer
  scores 1.0). No claim about a proven shortest description is
  made anywhere in this file (M55/M110/M127 -- NOT MET).
* Family coverage (M20/M24): the default propagation rotation
  covers symmetry/tiling-structured tasks; the explicit
  family="irregular" path covers BOUNDED irregularity
  (random-walk skyline + k parity-balanced deviations, proven
  unique at 25x25/50x50); it does NOT cover extreme random
  blobs -- recorded and asserted as a boundary with concrete
  refutations, never claimed otherwise.
* Confirmation policy (manager's decision under full autonomy,
  research/propagation-design.md): ``is_confirmed(task)`` /
  ``filter_confirmed(tasks)`` in ``engine/uniqueness.py``.
  Confirmed <=> unique AND method in {exhaustive, propagation}.
  Only confirmed tasks go into headline benchmark numbers;
  unproven tasks stay listable as labelled secondary diagnostics.

Working mode (Mohamed, 2026-12-10 03:16 EET): FULL AUTONOMY --
no questions to him; decide from his fixed direction; ambiguity
-> the most-consistent interpretation, recorded, keep working.

No mock data: every task here comes from the engine's own
generators, every verdict is cross-checked against the exhaustive
enumerator (``engine.uniqueness.check_uniqueness``) where the
enumerator can decide, and every number is measured in the run.
"""

import random
import re
import sys
import time
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from engine.blocks import COLORS, SYMBOLS, Block, Drawing  # noqa: E402
from engine.drawing import (  # noqa: E402
    _prop_content_rules,
    _shape_cells,
    generate_task,
)
from engine.propagate import (  # noqa: E402
    PropagationResult,
    propagate,
    prove_unique,
)
from engine.drawing import generate_propagation_task  # noqa: E402
from engine.rules import check_rules  # noqa: E402
from engine.textgen import describe, parse_description, prompt  # noqa: E402
from engine.uniqueness import (  # noqa: E402
    check_uniqueness,
    filter_confirmed,
    is_confirmed,
)
from engine.verify import format_drawing, verify_answer  # noqa: E402


# Seeds 301 / 302 (5x5) are certified unique by exhaustive
# enumeration in the old runs; seed 209 (5x5, 24 rules) came out
# not-unique under enumeration with the discriminator budget spent
# (20 added rules) and an exhibited second solution.
KNOWN_UNIQUE_5X5 = (301, 302)
NOT_UNIQUE_24_RULE_SEED = 209


def _prove(task):
    """prove_unique on a generated task's own rule set / ideal."""
    return prove_unique(
        task.rules, task.ideal, task.width, task.height,
        task.allowed_colors, task.allowed_symbols)


class TestSmallGridCorrectness(unittest.TestCase):
    def test_prove_unique_known_unique_5x5_without_enumeration(self):
        # The propagator must prove the known unique small tasks
        # WITHOUT enumeration: prove_unique on their rule sets
        # returns "proven" and the reconstruction equals the ideal.
        for seed in KNOWN_UNIQUE_5X5:
            with self.subTest(seed=seed):
                task = generate_task(seed=seed, width=5, height=5)
                self.assertTrue(
                    task.unique,
                    f"seed {seed}: precondition failed -- enumeration "
                    f"no longer certifies this task unique "
                    f"(method={task.uniqueness_method})")
                self.assertEqual(task.uniqueness_method, "exhaustive")
                # Precondition: the ideal really satisfies every rule.
                self.assertTrue(
                    all(r.satisfied for r in check_rules(
                        task.rules, task.ideal)),
                    f"seed {seed}: ideal violates its own rules")
                result = _prove(task)
                self.assertIsInstance(result, PropagationResult)
                self.assertEqual(
                    result.status, "proven",
                    f"seed {seed}: propagator did not prove a task "
                    f"enumeration certifies unique")
                self.assertEqual(result.assignment, task.ideal,
                                 f"seed {seed}: reconstruction != ideal")
                self.assertEqual(result.cells_forced, result.cells_total)
                self.assertEqual(result.cells_total, 5 * 5)
                self.assertTrue(result.steps,
                                f"seed {seed}: proven but no trace")
                self.assertEqual(result.n_steps, len(result.steps))

    def test_propagate_statuses_on_known_unique(self):
        # propagate itself must also reach "proven" on these rule
        # sets, with a full assignment equal to the ideal.
        for seed in KNOWN_UNIQUE_5X5:
            with self.subTest(seed=seed):
                task = generate_task(seed=seed, width=5, height=5)
                result = propagate(
                    task.rules, task.width, task.height,
                    task.allowed_colors, task.allowed_symbols)
                self.assertEqual(result.status, "proven")
                self.assertEqual(result.assignment, task.ideal)


class TestLargeSizes(unittest.TestCase):
    # A few seeds per size; at least one seed per size must yield
    # a propagation-unique task (generate_propagation_task returns
    # None when no attempt forces -- that is an honest miss, not a
    # proven task, so a size with zero successes fails loudly).
    SIZES = (13, 25, 50)
    SEEDS_PER_SIZE = (401, 402, 403)
    MAX_SECONDS_PER_TASK = 120.0

    def test_propagation_unique_at_large_sizes(self):
        for size in self.SIZES:
            successes = []
            timings = {}
            for seed in self.SEEDS_PER_SIZE:
                with self.subTest(size=size, seed=seed):
                    t0 = time.monotonic()
                    task = generate_propagation_task(
                        seed=seed, width=size, height=size)
                    elapsed = time.monotonic() - t0
                    timings[seed] = elapsed
                    self.assertLess(
                        elapsed, self.MAX_SECONDS_PER_TASK,
                        f"{size}x{size} seed {seed}: generation took "
                        f"{elapsed:.1f}s, over the "
                        f"{self.MAX_SECONDS_PER_TASK}s bound")
                    if task is None:
                        continue
                    self.assertTrue(
                        task.unique,
                        f"{size}x{size} seed {seed}: propagation task "
                        f"returned but unique is False")
                    self.assertEqual(
                        task.uniqueness_method, "propagation",
                        f"{size}x{size} seed {seed}: method is "
                        f"{task.uniqueness_method!r}, not 'propagation'")
                    # The ideal drawing satisfies all rules.
                    bad = [r for r in check_rules(task.rules, task.ideal)
                           if not r.satisfied]
                    self.assertEqual(
                        bad, [],
                        f"{size}x{size} seed {seed}: ideal violates "
                        f"{[r.rule_id for r in bad]}")
                    # Pinning discipline: positions a minority.
                    self.assertLess(
                        task.position_rule_fraction, 0.5,
                        f"{size}x{size} seed {seed}: "
                        f"position_rule_fraction="
                        f"{task.position_rule_fraction}")
                    successes.append(task)
            self.assertGreaterEqual(
                len(successes), 1,
                f"{size}x{size}: no seed produced a propagation-unique "
                f"task (seeds {self.SEEDS_PER_SIZE}, times "
                f"{ {s: round(v, 1) for s, v in timings.items()} })")
            # Record the real numbers for the report.
            print(f"\n[{size}x{size}] proven {len(successes)}/"
                  f"{len(self.SEEDS_PER_SIZE)} seeds; times (s): "
                  f"{ {s: round(v, 2) for s, v in timings.items()} }; "
                  f"position_rule_fraction: "
                  f"{[round(t.position_rule_fraction, 3) for t in successes]}; "
                  f"global_only_unique: "
                  f"{[t.global_only_unique for t in successes]}; "
                  f"n_rules: {[len(t.rules) for t in successes]}")


class TestCrossCheckVsEnumeration(unittest.TestCase):
    def test_propagator_agrees_with_enumeration_on_5x5(self):
        # Where exhaustive check_uniqueness DECIDES (unique or
        # not-unique), a "proven" claim from the propagator must
        # agree with it. A "proven" claim enumeration contradicts
        # is a soundness bug -- fail loudly. Where the propagator
        # stalls it must say "stalled", not "proven".
        # (Enumeration-unproven seeds are skipped for agreement:
        # the propagator may legitimately prove what enumeration
        # could not afford -- that is the point of propagation.)
        agreed_proven = 0
        agreed_not_proven = 0
        stalled = 0
        undecided = 0
        for seed in range(200, 206):
            with self.subTest(seed=seed):
                task = generate_task(seed=seed, width=5, height=5)
                report = check_uniqueness(
                    task.rules, task.ideal, task.width, task.height,
                    task.allowed_symbols, task.allowed_colors)
                result = _prove(task)
                self.assertIn(result.status,
                              ("proven", "stalled", "contradiction"))
                if report.method == "unproven":
                    undecided += 1
                    continue
                if report.unique:
                    self.assertEqual(
                        result.status, "proven",
                        f"seed {seed}: enumeration proves unique but "
                        f"propagator says {result.status!r}")
                    self.assertEqual(result.assignment, task.ideal)
                    agreed_proven += 1
                else:
                    # Enumeration found a second solution (or a
                    # freedom witness): "proven" here is a
                    # soundness bug.
                    self.assertNotEqual(
                        result.status, "proven",
                        f"seed {seed}: SOUNDNESS BUG -- propagator "
                        f"claims proven but enumeration says "
                        f"not-unique ({report.detail})")
                    self.assertIn(result.status, ("stalled",))
                    agreed_not_proven += 1
                    if result.status == "stalled":
                        stalled += 1
        print(f"\n[cross-check 5x5 seeds 200-205] enumeration-unique "
              f"and propagator-proven: {agreed_proven}; "
              f"enumeration-not-unique and propagator-not-proven: "
              f"{agreed_not_proven} (stalled: {stalled}); "
              f"enumeration-undecided (skipped): {undecided}")
        self.assertGreaterEqual(agreed_proven, 1)
        self.assertGreaterEqual(agreed_not_proven, 1)


class TestKnownFailurePreserved(unittest.TestCase):
    def test_24_rule_not_unique_case_never_proven(self):
        # The 5x5 24-rule case (seed 209): enumeration found a
        # second solution with the discriminator budget spent.
        # The propagator must NOT claim it "proven".
        task = generate_task(seed=NOT_UNIQUE_24_RULE_SEED,
                             width=5, height=5)
        self.assertEqual(len(task.rules), 24)
        self.assertFalse(task.unique)
        self.assertEqual(task.uniqueness_method, "not-unique")
        self.assertIn("discriminator budget spent",
                      task.uniqueness_detail)
        # Ground truth, independently: a second solution exists
        # and satisfies every rule.
        report = check_uniqueness(
            task.rules, task.ideal, task.width, task.height,
            task.allowed_symbols, task.allowed_colors)
        self.assertFalse(report.unique)
        self.assertIsNotNone(report.second_solution)
        self.assertNotEqual(report.second_solution, task.ideal)
        self.assertTrue(all(
            r.satisfied for r in check_rules(
                task.rules, report.second_solution)))
        result = _prove(task)
        self.assertNotEqual(
            result.status, "proven",
            "SOUNDNESS BUG -- propagator claims proven on the "
            "known not-unique 24-rule case (seed 209)")
        self.assertEqual(result.status, "stalled")


class TestSoundnessSpotChecks(unittest.TestCase):
    def test_no_contradiction_on_valid_generated_tasks(self):
        # Propagation must never report "contradiction" on a valid
        # generated task (the ideal satisfies all rules, so the
        # rule set is satisfiable by construction).
        for seed in KNOWN_UNIQUE_5X5:
            with self.subTest(seed=seed):
                task = generate_task(seed=seed, width=5, height=5)
                self.assertTrue(all(
                    r.satisfied for r in check_rules(
                        task.rules, task.ideal)))
                result = propagate(
                    task.rules, task.width, task.height,
                    task.allowed_colors, task.allowed_symbols)
                self.assertNotEqual(result.status, "contradiction",
                                    f"seed {seed}: valid task reported "
                                    f"as contradictory")
                proved = _prove(task)
                self.assertNotEqual(proved.status, "contradiction")
                if proved.status == "proven":
                    self.assertTrue(proved.steps,
                                    f"seed {seed}: proven with an "
                                    f"empty certificate trace")
                    self.assertGreater(proved.n_steps, 0)
                    self.assertGreater(proved.cells_forced, 0)


class TestTextPresentability(unittest.TestCase):
    """Purpose check (Mohamed, 2026-12-10): the engine exists to
    MEASURE THE INTELLIGENCE OF LANGUAGE MODELS, TEXTUALLY. The
    puzzles are the measurement instrument, not the product. So a
    large propagation task must still be fully text-presentable
    and text-scorable, with no format change: the prompt renders
    as text, the description round-trips through parse_description,
    and a text answer (the ideal drawing formatted as text) scores
    1.0 via the engine verifier. NOTE (M55/M110/M127): nothing
    here asserts a "proven shortest description" -- the reference
    text is the best KNOWN text, not a proven minimum
    (verify_read caps economy at 1.0 for exactly this reason).
    Scoring 1.0 means "the text answer is the ideal drawing",
    not "the description is proven optimal"."""

    SIZES = (13, 25)
    SEEDS_PER_SIZE = (401, 402, 403)

    def test_large_propagation_tasks_are_text_presentable_and_scorable(self):
        for size in self.SIZES:
            successes = 0
            for seed in self.SEEDS_PER_SIZE:
                with self.subTest(size=size, seed=seed):
                    task = generate_propagation_task(
                        seed=seed, width=size, height=size)
                    if task is None:
                        continue
                    successes += 1
                    self.assertTrue(task.unique)
                    self.assertEqual(task.uniqueness_method,
                                     "propagation")
                    # (a) prompt() renders as text, states the grid
                    # and the rules, and states the uniqueness claim
                    # -- and never states the ideal drawing's cells.
                    text_prompt = prompt(task)
                    self.assertIsInstance(text_prompt, str)
                    self.assertTrue(text_prompt)
                    self.assertIn(
                        f"Draw on a {size} by {size} grid of blocks",
                        text_prompt)
                    self.assertIn(
                        "There is exactly one drawing that satisfies "
                        "all the rules.", text_prompt)
                    # (b) describe() round-trips through
                    # parse_description with no format change.
                    text = describe(task)
                    self.assertIsInstance(text, str)
                    self.assertTrue(text)
                    parsed = parse_description(text)
                    self.assertEqual(parsed, task,
                                     f"{size}x{size} seed {seed}: "
                                     f"parsed task != original task")
                    self.assertEqual(describe(parsed), text,
                                     f"{size}x{size} seed {seed}: "
                                     f"re-described text differs")
                    self.assertTrue(parsed.unique)
                    # (c) a text answer -- the ideal drawing
                    # formatted as text -- scores 1.0 via the
                    # engine verifier, as a list of lines and as a
                    # single string.
                    answer_lines = list(format_drawing(task.ideal))
                    self.assertEqual(len(answer_lines), size)
                    result = verify_answer(task, answer_lines)
                    self.assertEqual(
                        result.result, 1.0,
                        f"{size}x{size} seed {seed}: ideal text "
                        f"answer scored {result.result}, "
                        f"form_issues={result.form_issues}")
                    self.assertEqual(result.verdict, 1.0)
                    self.assertEqual(result.form_issues, [])
                    self.assertTrue(result.all_satisfied)
                    result_str = verify_answer(
                        task, "\n".join(answer_lines))
                    self.assertEqual(result_str.result, 1.0)
                    self.assertEqual(result_str.verdict, 1.0)
            self.assertGreaterEqual(
                successes, 1,
                f"{size}x{size}: no seed produced a propagation task "
                f"to check text-presentability on "
                f"(seeds {self.SEEDS_PER_SIZE})")
            print(f"\n[text-presentability {size}x{size}] "
                  f"{successes}/{len(self.SEEDS_PER_SIZE)} seeds: "
                  f"prompt renders, describe round-trips, ideal "
                  f"text answer scores 1.0")


class TestFamilyCoverage(unittest.TestCase):
    """Acceptance-criteria check (M20/M24,
    research/propagation-design.md): the DEFAULT propagation
    rotation covers symmetry/tiling-structured tasks at any
    size and never issues an irregular shape. The explicit
    family="irregular" path (Worker C) covers bounded
    irregularity -- random-walk skyline + k deviations --
    proven unique at large sizes (TestIrregularLargeSizes).
    It does NOT cover extreme random blobs. Stated plainly: an
    extreme blob has O(area) entropy and no structure for the
    propagator to exploit, and pinning one would need a cover
    growing with its boundary runs, which is transcription,
    not intelligence (TestIrregularRefutations). Extreme
    irregular tasks keep their proven ideal (witness-first)
    but their uniqueness at large sizes stays unproven. No
    claim about a proven shortest description (M55/M110/M127)
    is made anywhere in this file: the reference text is the
    best KNOWN text, not a proven minimum."""

    SIZES = (13, 25)
    SEEDS_PER_SIZE = (401, 402, 403)

    def test_propagation_family_covers_structured_not_irregular(self):
        shape_kinds = {}
        rule_kinds_seen = set()
        n_tasks = 0
        for size in self.SIZES:
            for seed in self.SEEDS_PER_SIZE:
                with self.subTest(size=size, seed=seed):
                    task = generate_propagation_task(
                        seed=seed, width=size, height=size)
                    if task is None:
                        continue
                    n_tasks += 1
                    shape_kinds[task.shape_kind] = \
                        shape_kinds.get(task.shape_kind, 0) + 1
                    kinds = {r.kind for r in task.rules}
                    rule_kinds_seen |= kinds
                    # THE BOUNDARY (M20/M24): no DEFAULT-rotation
                    # propagation task is an irregular shape.
                    self.assertNotEqual(
                        task.shape_kind, "irregular",
                        f"{size}x{size} seed {seed}: propagation task "
                        f"claims the irregular family -- the "
                        f"default rotation does NOT issue irregular "
                        f"shapes (M20/M24)")
                    # The positive side: every propagation task is
                    # symmetry- and/or tiling-structured.
                    self.assertTrue(
                        bool(kinds & {"symmetry", "tiling"}),
                        f"{size}x{size} seed {seed}: propagation task "
                        f"has no symmetry or tiling rule "
                        f"(rule kinds: {sorted(kinds)}) -- it is not "
                        f"a symmetry/tiling-structured task")
        self.assertGreaterEqual(
            n_tasks, 1,
            "no propagation task was generated to check coverage on")
        print(f"\n[family coverage] {n_tasks} propagation tasks "
              f"(sizes {self.SIZES}, seeds {self.SEEDS_PER_SIZE}): "
              f"shape_kinds={shape_kinds}; "
              f"rule kinds seen={sorted(rule_kinds_seen)}; "
              f"irregular in default rotation: NO -- bounded "
              f"irregularity is explicit-family only (M20/M24)")

    def test_irregular_family_exists_in_engine_and_bounded_in_propagation(self):
        # Non-vacuity control: "irregular" is a real shape family
        # the general engine generates (a random connected blob
        # with no regular outline), so the boundary above is a
        # real exclusion, not an empty label. The engine in
        # general meets M20/M24 (irregular tasks with proven
        # ideals by witness-first construction); propagation
        # covers bounded irregularity explicitly, never extreme
        # blobs, and never via the default rotation.
        task = generate_task(seed=7, width=5, height=5,
                             shape_kind="irregular")
        self.assertEqual(task.shape_kind, "irregular")
        # The default rotation never issues one.
        prop = generate_propagation_task(seed=401, width=13, height=13)
        self.assertIsNotNone(prop)
        self.assertNotEqual(prop.shape_kind, "irregular")
        # The explicit bounded-irregularity family does, confirmed.
        irr = generate_propagation_task(
            seed=501, width=13, height=13, family="irregular")
        self.assertIsNotNone(irr)
        self.assertEqual(irr.shape_kind, "irregular")
        self.assertTrue(irr.unique)
        self.assertEqual(irr.uniqueness_method, "propagation")
        self.assertTrue(is_confirmed(irr))


class TestConfirmationPolicy(unittest.TestCase):
    """Benchmark policy -- CONFIRMED tasks only (manager's decision
    under full autonomy, research/propagation-design.md): a task is
    CONFIRMED when its ideal is proven correct AND its uniqueness
    is proven (method ``exhaustive`` or ``propagation``). Only
    confirmed tasks go into the headline benchmark numbers.
    UNPROVEN tasks may be used only as labelled secondary
    diagnostics, never in headline numbers. In practice confirmed
    <=> unique AND method in {exhaustive, propagation}: the ideal
    correctness is discharged at generation time (feasibility gate
    + same-checker verification + never-asks-without-ideal gate),
    and the helper states this explicitly instead of silently
    equating "issued" with "confirmed"."""

    def test_exhaustive_unique_is_confirmed(self):
        # Seeds 301/302 (5x5): certified unique by exhaustive
        # enumeration -- confirmed.
        for seed in KNOWN_UNIQUE_5X5:
            with self.subTest(seed=seed):
                task = generate_task(seed=seed, width=5, height=5)
                self.assertTrue(task.unique)
                self.assertEqual(task.uniqueness_method, "exhaustive")
                self.assertTrue(is_confirmed(task),
                                f"seed {seed}: exhaustive-unique task "
                                f"is not confirmed")

    def test_propagation_unique_is_confirmed(self):
        # A propagation-unique task (method="propagation") is
        # confirmed exactly as an exhaustive-unique one is.
        successes = 0
        for seed in (401, 402, 403):
            with self.subTest(seed=seed):
                task = generate_propagation_task(
                    seed=seed, width=13, height=13)
                if task is None:
                    continue
                successes += 1
                self.assertTrue(task.unique)
                self.assertEqual(task.uniqueness_method, "propagation")
                self.assertTrue(is_confirmed(task),
                                f"13x13 seed {seed}: propagation-unique "
                                f"task is not confirmed")
        self.assertGreaterEqual(
            successes, 1,
            "no propagation task was generated to check confirmation on")

    def test_unproven_is_not_confirmed(self):
        # Seeds 205/207 (5x5): the exhaustive check hit its node
        # budget -- uniqueness UNPROVEN. Ideal is proven correct,
        # uniqueness is not: not confirmed.
        for seed in (205, 207):
            with self.subTest(seed=seed):
                task = generate_task(seed=seed, width=5, height=5)
                self.assertFalse(task.unique)
                self.assertEqual(task.uniqueness_method, "unproven")
                self.assertTrue(task.uniqueness_detail)
                self.assertFalse(is_confirmed(task),
                                 f"seed {seed}: unproven task counted "
                                 f"as confirmed")

    def test_not_unique_is_not_confirmed(self):
        # Seed 209 (5x5, 24 rules): a second solution exists --
        # not unique, not confirmed.
        task = generate_task(seed=NOT_UNIQUE_24_RULE_SEED,
                             width=5, height=5)
        self.assertFalse(task.unique)
        self.assertEqual(task.uniqueness_method, "not-unique")
        report = check_uniqueness(
            task.rules, task.ideal, task.width, task.height,
            task.allowed_symbols, task.allowed_colors)
        self.assertFalse(report.unique)
        self.assertIsNotNone(report.second_solution)
        self.assertFalse(is_confirmed(task))

    def test_filter_confirmed_returns_confirmed_only(self):
        # A mixed list filters to confirmed-only: exhaustive-unique
        # + propagation-unique in, unproven + not-unique out.
        exhaustive_task = generate_task(seed=301, width=5, height=5)
        propagation_task = None
        for seed in (401, 402, 403):
            propagation_task = generate_propagation_task(
                seed=seed, width=13, height=13)
            if propagation_task is not None:
                break
        self.assertIsNotNone(
            propagation_task,
            "no propagation task was generated for the filter test")
        unproven_task = generate_task(seed=205, width=5, height=5)
        not_unique_task = generate_task(
            seed=NOT_UNIQUE_24_RULE_SEED, width=5, height=5)
        mixed = [unproven_task, exhaustive_task,
                 not_unique_task, propagation_task]
        confirmed = filter_confirmed(mixed)
        self.assertIsInstance(confirmed, list)
        self.assertEqual(
            {t.task_id for t in confirmed},
            {exhaustive_task.task_id, propagation_task.task_id},
            "filter_confirmed did not return exactly the confirmed tasks")
        for task in confirmed:
            self.assertTrue(is_confirmed(task))
        # The filter does not mutate or drop the input list: the
        # unconfirmed tasks are still there, in order.
        self.assertEqual(len(mixed), 4)
        self.assertEqual(mixed[0], unproven_task)
        self.assertEqual(mixed[2], not_unique_task)

    def test_unproven_tasks_remain_listable_as_labelled_diagnostics(self):
        # Unproven tasks are EXCLUDED from headline numbers but
        # NOT deleted: their status stays carried on the record,
        # so they remain usable as labelled secondary diagnostics.
        for seed, method in ((205, "unproven"),
                             (NOT_UNIQUE_24_RULE_SEED, "not-unique")):
            with self.subTest(seed=seed):
                task = generate_task(seed=seed, width=5, height=5)
                # Status recorded on the task object, not dropped.
                self.assertEqual(task.uniqueness_method, method)
                self.assertTrue(task.uniqueness_detail,
                                f"seed {seed}: no recorded reason for "
                                f"the {method} status")
                # Status recorded on the serialised record too.
                record = task.to_dict()
                self.assertEqual(record["uniqueness_method"], method)
                self.assertEqual(record["unique"], False)
                self.assertTrue(record["uniqueness_detail"])
                # And the task is still a complete, listable task:
                # ideal, rules and description all present.
                self.assertTrue(task.rules)
                self.assertIsNotNone(task.ideal)
                self.assertTrue(task.description)
                # ... while not confirmed, so it never leaks into
                # headline numbers.
                self.assertFalse(is_confirmed(task))
                self.assertEqual(filter_confirmed([task]), [])


class TestPinningDiscipline(unittest.TestCase):
    def test_position_rules_minority_on_propagation_unique(self):
        # Design requirement: uniqueness comes from interacting
        # global rules, so position rules must be a minority of
        # the rule set on propagation-unique tasks.
        for seed in KNOWN_UNIQUE_5X5:
            with self.subTest(seed=seed):
                task = generate_task(seed=seed, width=5, height=5)
                result = _prove(task)
                self.assertEqual(result.status, "proven")
                self.assertLess(
                    task.position_rule_fraction, 0.5,
                    f"seed {seed}: position_rule_fraction="
                    f"{task.position_rule_fraction} -- positions are "
                    f"not a minority")
        # Same discipline on a large propagation-unique task.
        task = generate_propagation_task(seed=401, width=13, height=13)
        if task is not None:
            self.assertTrue(task.unique)
            self.assertEqual(task.uniqueness_method, "propagation")
            self.assertLess(task.position_rule_fraction, 0.5,
                            "13x13: position_rule_fraction="
                            f"{task.position_rule_fraction}")
            print(f"\n[pinning] 5x5 seeds 301/302 prf: "
                  f"{[round(generate_task(seed=s, width=5, height=5).position_rule_fraction, 3) for s in KNOWN_UNIQUE_5X5]}; "
                  f"13x13 seed 401 prf: "
                  f"{round(task.position_rule_fraction, 3)}, "
                  f"global_only_unique: {task.global_only_unique}")

class TestIrregularLargeSizes(unittest.TestCase):
    """Bounded-irregularity family (Worker C, 2026-12-12):
    random-walk skyline + k parity-balanced holes/protrusions,
    checkerboard fill. Proven unique by prove_unique at 25x25
    and 50x50 -- no enumeration, rule count O(width + k), not
    O(area). Confirmed-only policy: these tasks are confirmed
    (unique + method="propagation") and may enter headline
    numbers; nothing from this path is issued unproven."""

    SIZES = (25, 50)
    SEEDS = (501, 502, 503)

    def test_irregular_unique_at_large_sizes(self):
        for size in self.SIZES:
            for seed in self.SEEDS:
                with self.subTest(size=size, seed=seed):
                    t0 = time.monotonic()
                    task = generate_propagation_task(
                        seed=seed, width=size, height=size,
                        family="irregular")
                    elapsed = time.monotonic() - t0
                    self.assertIsNotNone(
                        task, f"{size}x{size} seed {seed}: irregular "
                        f"generation returned None")
                    self.assertLess(elapsed, 120.0)
                    self.assertEqual(task.shape_kind, "irregular")
                    self.assertTrue(task.unique)
                    self.assertEqual(task.uniqueness_method,
                                     "propagation")
                    self.assertTrue(is_confirmed(task))
                    # No symmetry/tiling structure in disguise.
                    kinds = {r.kind for r in task.rules}
                    self.assertFalse(kinds & {"symmetry", "tiling"})
                    self.assertIn("adjacency_ban", kinds)
                    self.assertIn("exclusion", kinds)
                    # Ideal satisfies every rule (same checker).
                    bad = [r for r in check_rules(task.rules, task.ideal)
                           if not r.satisfied]
                    self.assertEqual(bad, [])
                    # Pinning discipline + sub-area rule count:
                    # positions a small minority, total rules
                    # O(width + k), far below the cell count.
                    self.assertLess(task.position_rule_fraction, 0.5)
                    self.assertLess(len(task.rules), size * size // 10)
                    # Irregular outline: many distinct column
                    # filled-counts, and the filled set is not
                    # mirror-symmetric on either axis.
                    filled = {(b.x, b.y)
                              for b in task.ideal.filled_cells()}
                    col_counts = {sum(1 for (x, _y) in filled
                                      if x == cx)
                                  for cx in range(size)}
                    self.assertGreaterEqual(len(col_counts), 5)
                    self.assertFalse(all(
                        (size - 1 - x, y) in filled
                        for (x, y) in filled))
                    self.assertFalse(all(
                        (x, size - 1 - y) in filled
                        for (x, y) in filled))
                    # The certificate re-proves independently.
                    result = _prove(task)
                    self.assertEqual(result.status, "proven")
                    self.assertEqual(result.assignment, task.ideal)
                    print(f"\n[irregular {size}x{size} seed {seed}] "
                          f"filled={task.ideal.n_filled} "
                          f"rules={len(task.rules)} "
                          f"prf={task.position_rule_fraction:.3f} "
                          f"global_only={task.global_only_unique} "
                          f"t={elapsed:.2f}s; "
                          f"{task.uniqueness_detail.split('; family=')[-1]}")

    def test_irregular_deviations_parameter(self):
        # k is a real parameter: 0 deviations (pure skyline) and
        # 25 (applied in parity-balanced pairs, so 25 or 26)
        # both prove unique at 25x25; the applied count is
        # recorded in the task detail.
        for dev in (0, 25):
            with self.subTest(deviations=dev):
                task = generate_propagation_task(
                    seed=501, width=25, height=25,
                    family="irregular", deviations=dev)
                self.assertIsNotNone(task)
                self.assertTrue(task.unique)
                self.assertTrue(is_confirmed(task))
                m = re.search(r"deviations_applied=(\d+)",
                              task.uniqueness_detail)
                self.assertIsNotNone(m, task.uniqueness_detail)
                applied = int(m.group(1))
                self.assertIn(applied, (dev, dev + 1))
                result = _prove(task)
                self.assertEqual(result.status, "proven")
        # deviations outside the irregular family is an error,
        # never silently ignored.
        with self.assertRaises(ValueError):
            generate_propagation_task(
                seed=501, width=13, height=13, family="symmetry",
                deviations=4)
        with self.assertRaises(ValueError):
            generate_propagation_task(
                seed=501, width=13, height=13, family="irregular",
                deviations=-1)

    def test_irregular_text_presentable_and_scorable(self):
        # Same text pipeline, no format change, at 25x25.
        task = generate_propagation_task(
            seed=501, width=25, height=25, family="irregular")
        self.assertIsNotNone(task)
        text_prompt = prompt(task)
        self.assertIn("Draw on a 25 by 25 grid of blocks", text_prompt)
        self.assertIn("There is exactly one drawing that satisfies "
                      "all the rules.", text_prompt)
        text = describe(task)
        parsed = parse_description(text)
        self.assertEqual(parsed, task)
        self.assertEqual(describe(parsed), text)
        answer_lines = list(format_drawing(task.ideal))
        self.assertEqual(len(answer_lines), 25)
        result = verify_answer(task, answer_lines)
        self.assertEqual(result.result, 1.0)
        self.assertEqual(result.verdict, 1.0)
        self.assertEqual(result.form_issues, [])
        print(f"\n[irregular text 25x25] prompt_chars="
              f"{len(text_prompt)} rules={len(task.rules)} "
              f"describe round-trips, ideal text answer scores 1.0")


class TestIrregularRefutations(unittest.TestCase):
    """Mandatory refutations for the irregular extension.

    R-blob (incompleteness / content-rules limit): an extreme
    random blob at 25x25 with only content rules (equal
    division + counts) -- the propagator stalls with 0 cells
    forced, and a different same-size shape satisfies the same
    rules, so the rules genuinely do not pin the shape (Lean
    R3 is the miniature). This is the exact limit: extreme
    blobs stay unproven at large sizes.

    R-swap (naive-extension counterexample): the bounded-
    irregularity rules WITHOUT the position seeds admit the
    colour swap as a second solution; the propagator stalls
    (as it must -- claiming "proven" would be a soundness
    bug), and global_only_unique is honestly False (Lean R4).
    """

    def test_extreme_blob_content_rules_stall_and_do_not_pin(self):
        size, seed = 25, 12
        rng = random.Random(seed)
        cells = _shape_cells(rng, size, size, "irregular")
        ideal = Drawing.from_cells(size, size, [
            Block(x=x, y=y, color="red", symbol="*")
            for (x, y) in sorted(cells)])
        rules = _prop_content_rules("red", "*", len(cells))
        # The ideal satisfies its content rules by construction.
        self.assertTrue(all(r.satisfied
                            for r in check_rules(rules, ideal)))
        result = prove_unique(rules, ideal, size, size,
                              COLORS[:4], SYMBOLS[:4], probe=False)
        self.assertEqual(
            result.status, "stalled",
            "content rules alone must not prove a blob unique")
        self.assertEqual(result.cells_forced, 0)
        self.assertEqual(result.cells_total, size * size)
        # Ground truth: a different shape of the same size
        # satisfies exactly the same content rules.
        others = [(x, y) for y in range(size) for x in range(size)
                  if (x, y) not in cells]
        alt_cells = set(sorted(cells)[1:]) | {others[0]}
        alt = Drawing.from_cells(size, size, [
            Block(x=x, y=y, color="red", symbol="*")
            for (x, y) in sorted(alt_cells)])
        self.assertNotEqual(alt, ideal)
        self.assertTrue(all(r.satisfied
                            for r in check_rules(rules, alt)))
        print(f"\n[R-blob {size}x{size} seed {seed}] filled="
              f"{len(cells)} content-only status={result.status} "
              f"forced={result.cells_forced}/{result.cells_total}; "
              f"same-size different shape satisfies all rules")

    def test_irregular_without_seeds_colour_swap_second_solution(self):
        task = generate_propagation_task(
            seed=501, width=25, height=25, family="irregular")
        self.assertIsNotNone(task)
        self.assertTrue(task.unique)
        # Honest record: uniqueness needs the position seeds.
        self.assertFalse(task.global_only_unique)
        global_rules = [r for r in task.rules if r.kind != "position"]
        result = prove_unique(
            global_rules, task.ideal, task.width, task.height,
            task.allowed_colors, task.allowed_symbols, probe=False)
        self.assertEqual(
            result.status, "stalled",
            "SOUNDNESS BUG if proven: without seeds the colour "
            "swap is a second solution")
        # Exhibit the second solution: swap the two checkerboard
        # colours everywhere; every non-position rule still holds.
        eq = next(r for r in task.rules
                  if r.kind == "equal_division"
                  and r.get("target") == "color")
        color_a, color_b = eq.get("values").split(",")
        swapped = Drawing.from_cells(task.width, task.height, [
            Block(x=b.x, y=b.y,
                  color=color_b if b.color == color_a else color_a,
                  symbol=b.symbol)
            for b in task.ideal.filled_cells()])
        self.assertNotEqual(swapped, task.ideal)
        self.assertTrue(all(
            r.satisfied for r in check_rules(global_rules, swapped)))
        # And the seeds really do exclude the swap.
        self.assertFalse(all(
            r.satisfied for r in check_rules(task.rules, swapped)))
        print(f"\n[R-swap 25x25 seed 501] without position seeds: "
              f"status={result.status} forced="
              f"{result.cells_forced}/{result.cells_total}; "
              f"colour-swapped drawing satisfies all "
              f"{len(global_rules)} non-position rules")



if __name__ == "__main__":
    unittest.main()
