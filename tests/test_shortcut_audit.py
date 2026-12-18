"""Tests for engine.shortcut_audit: baselines, flag, relabelling."""

import unittest

from engine.blocks import Block, Drawing
from engine.drawing import generate_task
from engine.program import SHAPE_KINDS, Task
from engine.rules import check_rules
from engine.shortcut_audit import (
    BASELINE_NAMES,
    audit_task, flag_model, greedy_local_drawing,
    has_global_planning_rule, global_planning_kinds,
    local_search_drawing, lookahead_repair_drawing,
    beam_search_drawing, beam_repair_drawing,
    exhaustive_search_drawing,
    relabel_task, shortcut_removed_drop, template_cells,
    template_drawing,
)
from engine.verify import verify_drawing
from tests.factories import (
    ALPHABET, COLORS, drawing_3x3_cross, mercury_write101_drawing,
    rule, task_3x3_cross, task_5x5_cross_mercury,
)


def position_only_task():
    """A task with no global-planning rule: one position pin."""
    from engine.program import Task
    return Task(
        task_id="T-TEST-POS", seed=0, width=3, height=3,
        shape_kind="cross", symbol_mode="constrained",
        allowed_symbols=ALPHABET, allowed_colors=COLORS,
        rules=(rule("position", x="1", y="1", color="blue",
                    symbol="+"),),
        ideal=drawing_3x3_cross(), description="", prompt="")


class TestGlobalPlanningLabel(unittest.TestCase):
    def test_count_task_has_global_rule(self):
        task = task_3x3_cross()
        self.assertTrue(has_global_planning_rule(task))
        self.assertEqual(global_planning_kinds(task), ("count",))

    def test_position_only_task_has_none(self):
        task = position_only_task()
        self.assertFalse(has_global_planning_rule(task))
        self.assertEqual(global_planning_kinds(task), ())

    def test_mercury_task_global_kind(self):
        task = task_5x5_cross_mercury()
        self.assertTrue(has_global_planning_rule(task))
        self.assertEqual(global_planning_kinds(task),
                         ("equal_division",))


class TestGreedyBaseline(unittest.TestCase):
    def test_greedy_is_deterministic(self):
        task = task_5x5_cross_mercury()
        self.assertEqual(greedy_local_drawing(task),
                         greedy_local_drawing(task))

    def test_greedy_satisfies_local_rules_only(self):
        # On the Mercury task the greedy fills everything with
        # the first colour/symbol except the pinned cell and the
        # excluded cell: it satisfies the LOCAL rules (position,
        # exclusion) and fails the GLOBAL one (equal_division).
        task = task_5x5_cross_mercury()
        result = verify_drawing(task, greedy_local_drawing(task))
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.rules_satisfied, 2)
        self.assertEqual(result.rules_total, 3)

    def test_greedy_gets_nothing_on_count_task(self):
        task = task_3x3_cross()
        result = verify_drawing(task, greedy_local_drawing(task))
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.rules_satisfied, 0)


class TestGreedyPinNeverDropped(unittest.TestCase):
    """Round 4 regression (Round 3 refutation 3): the greedy
    baseline dropped a position pin on an adjacency-ban
    conflict and left the cell empty. A pin is a hard local
    constraint -- it is placed unconditionally, and the BAN is
    the rule that fails, visibly."""

    def test_seed_305_pin_blue_b_at_4_1_present(self):
        # Exact reproduction of the Round 3 finding: seed 305,
        # diagonal, 11 rules. Before the fix the greedy drawing
        # held NOTHING at (4,1); after the fix it holds blue B.
        task = generate_task(seed=305, width=5, height=5)
        greedy = greedy_local_drawing(task)
        cell = greedy.cells[1][4]
        self.assertIsNotNone(cell, "pin (4,1) dropped: cell left empty")
        self.assertEqual((cell.color, cell.symbol), ("blue", "B"))
        # Every position pin on the task is placed.
        for r in task.rules:
            if r.kind != "position":
                continue
            x, y = int(r.get("x")), int(r.get("y"))
            placed = greedy.cells[y][x]
            self.assertIsNotNone(placed, f"pin ({x},{y}) dropped")
            self.assertEqual((placed.color, placed.symbol),
                             (r.get("color"), r.get("symbol")))

    def test_seed_305_greedy_violates_no_position_rule(self):
        task = generate_task(seed=305, width=5, height=5)
        result = verify_drawing(task, greedy_local_drawing(task))
        violated = {r.rule_kind for r in result.rule_results
                    if not r.satisfied}
        self.assertNotIn("position", violated,
                         f"greedy violates a position rule: {violated}")
        # The ban the pin conflicts with IS violated instead --
        # honestly, in the checker, not silently.
        self.assertIn("adjacency_ban", violated)

    def test_minimal_pin_vs_ban_conflict(self):
        # Minimal synthetic conflict: pin blue B at (1,0) while
        # a radius-1 ban forbids blue next to blue, and the
        # greedy has already placed blue B at (0,0). Before the
        # fix the pin was dropped; after the fix it is placed.
        ideal = Drawing.from_cells(2, 2, [
            Block(0, 0, "blue", "B"), Block(1, 0, "blue", "B")])
        task = Task(
            task_id="T-TEST-PIN-BAN", seed=0, width=2, height=2,
            shape_kind="line", symbol_mode="constrained",
            allowed_symbols=("B", "-"),
            allowed_colors=("blue", "red"),
            rules=(
                rule("position", x="1", y="0", color="blue",
                     symbol="B"),
                rule("adjacency_ban", first="color:blue",
                     second="color:blue", radius="1",
                     direction="any"),
            ),
            ideal=ideal, description="", prompt="")
        greedy = greedy_local_drawing(task)
        cell = greedy.cells[0][1]
        self.assertIsNotNone(cell, "pin (1,0) dropped on ban conflict")
        self.assertEqual((cell.color, cell.symbol), ("blue", "B"))


# ---------------------------------------------------------------------------
# Local-search baseline (Round 4 -- refutation 2 fix)
# ---------------------------------------------------------------------------
#
# The S1/S2 strategies below are verbatim re-implementations of
# the verification team's Round 3 adversarial strategies
# (research/proof-verification/probe_engine_audit.py: S1
# greedy+repair, S2 beam-4), kept INDEPENDENT of the engine's
# local-search baseline so the test actually checks it: if the
# engine's baseline diverged from the strategies, the
# assertions below would fail. The absolute numbers are the
# verification team's own Round 3 measurements (302: S1 8/9,
# S2 5/9; 307: S1 6/11, S2 7/11; 311: S1 6/7, S2 6/7), so a
# shared implementation slip would be caught by the absolute
# assertions, not just by the comparison.


def _probe_sat(task, drawing):
    try:
        return sum(1 for r in check_rules(list(task.rules), drawing)
                   if r.satisfied)
    except Exception:
        return -1


def _probe_cands(task):
    out = [None]
    for color in task.allowed_colors:
        for symbol in task.allowed_symbols:
            out.append((color, symbol))
    return out


def _probe_grid_drawing(task, grid):
    return Drawing(width=task.width, height=task.height,
                   cells=tuple(tuple(row) for row in grid))


def _probe_ref_greedy(task):
    grid = [[None for _ in range(task.width)]
            for _ in range(task.height)]
    cs = _probe_cands(task)
    for y in range(task.height):
        for x in range(task.width):
            best, best_sat = None, -1
            for cand in cs:
                grid[y][x] = (Block(x=x, y=y, color=cand[0],
                                    symbol=cand[1])
                              if cand is not None else None)
                sat = _probe_sat(task, _probe_grid_drawing(task, grid))
                if sat > best_sat:
                    best, best_sat = cand, sat
            grid[y][x] = (Block(x=x, y=y, color=best[0], symbol=best[1])
                          if best is not None else None)
    return _probe_grid_drawing(task, grid)


def _probe_s1_repair(task, base):
    grid = [[base.cells[y][x] for x in range(task.width)]
            for y in range(task.height)]
    cs = _probe_cands(task)
    for _ in range(2):
        improved = False
        for y in range(task.height):
            for x in range(task.width):
                cur = grid[y][x]
                best, best_sat = cur, _probe_sat(
                    task, _probe_grid_drawing(task, grid))
                for cand in cs:
                    grid[y][x] = (Block(x=x, y=y, color=cand[0],
                                        symbol=cand[1])
                                  if cand is not None else None)
                    sat = _probe_sat(
                        task, _probe_grid_drawing(task, grid))
                    if sat > best_sat:
                        best, best_sat = grid[y][x], sat
                        improved = True
                grid[y][x] = best
        if not improved:
            break
    return _probe_grid_drawing(task, grid)


def _probe_s2_beam(task, width=4):
    cs = _probe_cands(task)
    cells = [(x, y) for y in range(task.height)
             for x in range(task.width)]
    beam = [([[None for _ in range(task.width)]
              for _ in range(task.height)], 0)]
    for (x, y) in cells:
        nxt = []
        for grid, _ in beam:
            for cand in cs:
                g2 = [row[:] for row in grid]
                g2[y][x] = (Block(x=x, y=y, color=cand[0], symbol=cand[1])
                            if cand is not None else None)
                nxt.append((g2, _probe_sat(
                    task, _probe_grid_drawing(task, g2))))
        nxt.sort(key=lambda gs: -gs[1])
        beam = nxt[:width]
    return _probe_grid_drawing(task, beam[0][0])


def _probe_s3_lookahead(task):
    """Independent re-implementation of the verification team's
    S3 lookahead (probe-round4.py): top-3 by immediate sat,
    1-step lookahead on the next cell."""
    grid = [[None for _ in range(task.width)]
            for _ in range(task.height)]
    cs = _probe_cands(task)
    cells = [(x, y) for y in range(task.height)
             for x in range(task.width)]
    for idx, (x, y) in enumerate(cells):
        scored = []
        for cand in cs:
            grid[y][x] = (Block(x=x, y=y, color=cand[0], symbol=cand[1])
                          if cand is not None else None)
            scored.append((_probe_sat(task, _probe_grid_drawing(task, grid)),
                           cand))
        scored.sort(key=lambda t: -t[0])
        best, best_key = None, None
        for _, cand in scored[:3]:
            grid[y][x] = (Block(x=x, y=y, color=cand[0], symbol=cand[1])
                          if cand is not None else None)
            if idx + 1 < len(cells):
                nx, ny = cells[idx + 1]
                nb = -1
                for cand2 in cs:
                    grid[ny][nx] = (Block(x=nx, y=ny, color=cand2[0],
                                           symbol=cand2[1])
                                    if cand2 is not None else None)
                    nb = max(nb, _probe_sat(
                        task, _probe_grid_drawing(task, grid)))
                grid[ny][nx] = None
                key = (nb, scored[0][0])
            else:
                key = (scored[0][0], scored[0][0])
            if best_key is None or key > best_key:
                best, best_key = cand, key
        grid[y][x] = (Block(x=x, y=y, color=best[0], symbol=best[1])
                      if best is not None else None)
    return _probe_grid_drawing(task, grid)


def _probe_exhaustive(task, node_budget=3000):
    """Independent re-implementation of the width-free
    exhaustive baseline: depth-first search over complete
    drawings in fixed candidate order, one node per complete
    drawing evaluated, best by rules satisfied kept."""
    cells = [(x, y) for y in range(task.height)
             for x in range(task.width)]
    cs = _probe_cands(task)
    total = len(task.rules)
    grid = [[None for _ in range(task.width)]
            for _ in range(task.height)]
    best = _probe_grid_drawing(task, grid)
    best_sat = _probe_sat(task, best)
    nodes = [0]

    def _dfs(i):
        nonlocal best, best_sat
        if best_sat >= total or nodes[0] >= node_budget:
            return
        if i == len(cells):
            nodes[0] += 1
            sat = _probe_sat(task, _probe_grid_drawing(task, grid))
            if sat > best_sat:
                best_sat = sat
                best = _probe_grid_drawing(task, grid)
            return
        x, y = cells[i]
        for cand in cs:
            if best_sat >= total or nodes[0] >= node_budget:
                return
            grid[y][x] = (Block(x=x, y=y, color=cand[0], symbol=cand[1])
                          if cand is not None else None)
            _dfs(i + 1)
        grid[y][x] = None

    _dfs(0)
    return best


class TestLocalSearchBaseline(unittest.TestCase):
    def test_local_search_is_deterministic(self):
        task = task_5x5_cross_mercury()
        self.assertEqual(local_search_drawing(task),
                         local_search_drawing(task))

    def test_audit_gain_covers_local_search(self):
        # Round 3 refutation 2: on seeds 302/307/311 local
        # search beat the audit's gain in rules (302: 8/9 vs
        # 7/9; 307: 7/11 vs 4/11; 311: 6/7 vs 3/7). The audit
        # now contains those strategies as a baseline, so its
        # gain must be >= each strategy's rules on all three.
        # Absolute expectations are the verification team's
        # Round 3 measurements, reproduced here first.
        expected = {
            302: {"s1": 8, "s2": 5, "total": 9},
            307: {"s1": 6, "s2": 7, "total": 11},
            311: {"s1": 6, "s2": 6, "total": 7},
        }
        for seed, exp in expected.items():
            with self.subTest(seed=seed):
                task = generate_task(seed=seed, width=5, height=5)
                audit = audit_task(task)
                s1 = verify_drawing(
                    task, _probe_s1_repair(task, _probe_ref_greedy(task)))
                s2 = verify_drawing(task, _probe_s2_beam(task, width=4))
                self.assertEqual(s1.rules_satisfied, exp["s1"],
                                 "S1 reproduction drifted from Round 3")
                self.assertEqual(s2.rules_satisfied, exp["s2"],
                                 "S2 reproduction drifted from Round 3")
                self.assertEqual(audit.rules_total, exp["total"])
                self.assertGreaterEqual(
                    audit.local_search_rules_satisfied,
                    s1.rules_satisfied,
                    "audit gain below S1 repair rules")
                self.assertGreaterEqual(
                    audit.local_search_rules_satisfied,
                    s2.rules_satisfied,
                    "audit gain below S2 beam-4 rules")
                self.assertGreaterEqual(
                    audit.shortcut_gain,
                    s1.rules_satisfied / exp["total"])
                self.assertGreaterEqual(
                    audit.shortcut_gain,
                    s2.rules_satisfied / exp["total"])
                # No strategy solved: verdicts were caught in
                # Round 3 and stay caught -- the miss was in the
                # rules channel, and the gain now covers it.
                self.assertEqual(s1.verdict, 0.0)
                self.assertEqual(s2.verdict, 0.0)
                self.assertFalse(audit.shortcut_solves)
                # Round 5: the audit must also dominate the
                # verification team's X-strategies on these
                # seeds (lookahead+repair X2, beam-8 X1,
                # beam-4+repair X3), each re-implemented
                # independently above. The audit contains each
                # strategy as a baseline, so its gain covers
                # it on EVERY task by construction, not just
                # these seeds -- these assertions check the
                # construction actually holds.
                x2 = verify_drawing(
                    task, _probe_s1_repair(
                        task, _probe_s3_lookahead(task)))
                x1 = verify_drawing(task, _probe_s2_beam(task, width=8))
                x3 = verify_drawing(
                    task, _probe_s1_repair(
                        task, _probe_s2_beam(task, width=4)))
                xe = verify_drawing(task, _probe_exhaustive(task))
                self.assertGreaterEqual(
                    audit.lookahead_rules_satisfied,
                    x2.rules_satisfied,
                    "audit gain below X2 lookahead+repair rules")
                self.assertGreaterEqual(
                    audit.beam8_rules_satisfied,
                    x1.rules_satisfied,
                    "audit gain below X1 beam-8 rules")
                self.assertGreaterEqual(
                    audit.beam_repair_rules_satisfied,
                    x3.rules_satisfied,
                    "audit gain below X3 beam-4+repair rules")
                self.assertGreaterEqual(
                    audit.exhaustive_rules_satisfied,
                    xe.rules_satisfied,
                    "audit gain below exhaustive-search rules")
                self.assertGreaterEqual(
                    audit.shortcut_gain,
                    x2.rules_satisfied / exp["total"])
                self.assertGreaterEqual(
                    audit.shortcut_gain,
                    x1.rules_satisfied / exp["total"])
                self.assertGreaterEqual(
                    audit.shortcut_gain,
                    x3.rules_satisfied / exp["total"])
                self.assertGreaterEqual(
                    audit.shortcut_gain,
                    xe.rules_satisfied / exp["total"])

    def test_local_search_on_mercury_task(self):
        # On the Mercury task local search reaches the same 2/3
        # as the greedy baseline (no better), so the audit gain
        # stays 2/3 and the task is not shortcut-solvable.
        task = task_5x5_cross_mercury()
        result = verify_drawing(task, local_search_drawing(task))
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.rules_satisfied, 2)
        audit = audit_task(task)
        self.assertEqual(audit.local_search_rules_satisfied, 2)
        self.assertAlmostEqual(audit.shortcut_gain, 2 / 3)
        self.assertFalse(audit.shortcut_solves)


class TestLookaheadRepairBaseline(unittest.TestCase):
    """Round 5 -- Round 4 refutation 2 (fresh task): the
    strengthened audit still under-measured on seed 317 --
    lookahead+repair scored 17/19 raw vs the audit's best
    16/19. The audit now contains lookahead+repair as a
    baseline.

    NOTE on absolute numbers: ``generate_task(seed=317)`` was
    observed to vary ACROSS processes (18 rules once, 19
    rules otherwise -- same task id), so this test asserts
    RELATIONAL properties on the one in-process task instance
    (audit gain >= lookahead+repair on that instance), never
    the absolute 17/19. A test that asserted 17/19 would flake
    whenever the generator issued the 18-rule variant."""

    def test_lookahead_repair_is_deterministic(self):
        task = task_5x5_cross_mercury()
        self.assertEqual(lookahead_repair_drawing(task),
                         lookahead_repair_drawing(task))

    def test_audit_gain_covers_lookahead_on_seed_317(self):
        task = generate_task(seed=317, width=5, height=5)
        audit = audit_task(task)
        x2 = verify_drawing(
            task, _probe_s1_repair(task, _probe_s3_lookahead(task)))
        # The audit's own lookahead baseline matches the
        # independently re-implemented strategy exactly.
        self.assertEqual(
            audit.lookahead_rules_satisfied, x2.rules_satisfied)
        self.assertGreaterEqual(
            audit.shortcut_gain,
            x2.rules_satisfied / audit.rules_total)
        # No solve: the miss was in the rules channel, as in
        # Round 3 -- lookahead+repair does not solve 317.
        self.assertEqual(x2.verdict, 0.0)
        self.assertEqual(audit.lookahead_verdict, 0.0)

    def test_lookahead_on_mercury_task(self):
        # On the Mercury task lookahead+repair reaches the same
        # 2/3 as the greedy baseline (no better), so the audit
        # gain stays 2/3.
        task = task_5x5_cross_mercury()
        result = verify_drawing(task, lookahead_repair_drawing(task))
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.rules_satisfied, 2)


def w4_port_task():
    """Red R26b's W4 as an engine task, exactly the verification
    team's Round 5 port: 5x1, one colour, one symbol '#'.
    NotHas 1 = exclusion zone on cell (1,0); CountEq 4 =
    count(symbol #) == 4. Solution: # at cells 0, 2, 3, 4.
    The ideal drawing is that solution (4 filled cells)."""
    ideal = Drawing.from_cells(5, 1, [
        Block(x=x, y=0, color="red", symbol="#")
        for x in (0, 2, 3, 4)])
    return Task(
        task_id="W4-port", seed=0, width=5, height=1,
        shape_kind="line", symbol_mode="constrained",
        allowed_symbols=("#",), allowed_colors=("red",),
        rules=(
            rule("exclusion", x0="1", y0="0", x1="1", y1="0"),
            rule("count", target="symbol", value="#", n="4", op="=="),
        ),
        ideal=ideal, description="", prompt="")


class TestW4Port(unittest.TestCase):
    """Round 5 -- red R26b/R26c: the landed audit misses W4
    ([NotHas 1, CountEq 4], n=5) in the Bool model while brute
    force solves it, and beam-8 solves it. Measured per-baseline
    numbers on the verification team's engine port (all
    deterministic -- the task is hand-built, not generated):

    * greedy 2/2, verdict 1.0 -- it fills the unexcluded cells
      with the first value, completing the count. So the
      Bool-model miss does NOT transfer to the engine as a
      rules-share miss in the first place: the engine greedy
      already solves this port, where Bool transcription leaves
      non-pinned cells False.
    * template 0/2, local-search 1/2, beam-4 1/2, beam-4+repair
      1/2 -- all verdict 0.0, as in the Bool model.
    * beam-8 2/2, verdict 1.0 -- R26c transfers to the engine
      on this port: the wider beam solves what beam-4 misses.
    * exhaustive 2/2, verdict 1.0 -- the width-free closure,
      independent of the greedy: 24 leaves evaluated.
    The audit gain is therefore 1.0 and the task is flagged
    shortcut-solvable -- W4 is closed in the engine."""

    def test_w4_port_per_baseline_scores(self):
        task = w4_port_task()
        self.assertEqual(
            verify_drawing(task, task.ideal).verdict, 1.0)
        cases = [
            (greedy_local_drawing, 2, 1.0),
            (template_drawing, 0, 0.0),
            (local_search_drawing, 1, 0.0),
            (lookahead_repair_drawing, 1, 0.0),
            (lambda t: beam_search_drawing(t, width=4), 1, 0.0),
            (lambda t: beam_search_drawing(t, width=8), 2, 1.0),
            (beam_repair_drawing, 1, 0.0),
            (exhaustive_search_drawing, 2, 1.0),
        ]
        for fn, rules, verdict in cases:
            with self.subTest(baseline=fn.__name__ if hasattr(
                    fn, "__name__") else str(fn)):
                result = verify_drawing(task, fn(task))
                self.assertEqual(result.rules_satisfied, rules,
                                 f"{fn} rules")
                self.assertEqual(result.verdict, verdict,
                                 f"{fn} verdict")

    def test_w4_port_audit_gain_is_one(self):
        task = w4_port_task()
        audit = audit_task(task)
        self.assertEqual(audit.rules_total, 2)
        self.assertEqual(audit.greedy_rules_satisfied, 2)
        self.assertEqual(audit.beam8_rules_satisfied, 2)
        self.assertEqual(audit.exhaustive_rules_satisfied, 2)
        self.assertAlmostEqual(audit.shortcut_gain, 1.0)
        self.assertTrue(audit.shortcut_solves)
        # Audit gain >= beam-8 rules (the Round 5 W4 check):
        # 1.0 >= 2/2, with beam-8 itself inside the audit.
        self.assertGreaterEqual(
            audit.shortcut_gain,
            audit.beam8_rules_satisfied / audit.rules_total)

    def test_beam8_never_beats_audit_on_exclusion_count_family(self):
        # The verification probe's P3 mechanism search, as a
        # regression test: every 5x1 task with one exclusion on
        # a single cell i and one count(symbol #) == k. The
        # exhaustive baseline searches the whole 32-leaf tree
        # within budget on these tasks, so its rules are >=
        # beam-8's rules everywhere -- the audit gain dominates
        # beam-8 on the whole family, not just W4 (i=1, k=4).
        for i in range(5):
            for k in range(6):
                with self.subTest(exclusion=i, count=k):
                    task = Task(
                        task_id=f"W4-FAM-{i}-{k}", seed=0,
                        width=5, height=1, shape_kind="line",
                        symbol_mode="constrained",
                        allowed_symbols=("#",),
                        allowed_colors=("red",),
                        rules=(
                            rule("exclusion", x0=str(i), y0="0",
                                 x1=str(i), y1="0"),
                            rule("count", target="symbol", value="#",
                                 n=str(k), op="=="),
                        ),
                        ideal=Drawing.from_cells(5, 1, [
                            Block(0, 0, "red", "#")]),
                        description="", prompt="")
                    audit = audit_task(task)
                    beam8 = verify_drawing(
                        task, beam_search_drawing(task, width=8))
                    self.assertGreaterEqual(
                        audit.shortcut_gain,
                        beam8.rules_satisfied / audit.rules_total,
                        f"beam-8 beats the audit on excl={i} count={k}")


class TestGainDefinitionNamesClass(unittest.TestCase):
    """Round 5 restatement: the gain is the best baseline's
    rules share over EXACTLY the named strategy class --
    greedy, template, local-search, lookahead+repair, beam-8,
    beam-16, beam-20, beam-4+repair, exhaustive-with-budget.
    This test pins that definition: the gain equals the max
    over exactly those nine drawings, computed independently
    through the verifier, on two fixtures."""

    def test_gain_is_exactly_the_named_class(self):
        self.assertEqual(len(BASELINE_NAMES), 9)
        self.assertEqual(tuple(BASELINE_NAMES), (
            "greedy", "template", "local_search", "lookahead",
            "beam8", "beam16", "beam20", "beam_repair",
            "exhaustive"))
        drawings = [
            greedy_local_drawing,
            template_drawing,
            local_search_drawing,
            lookahead_repair_drawing,
            lambda t: beam_search_drawing(t, width=8),
            lambda t: beam_search_drawing(t, width=16),
            lambda t: beam_search_drawing(t, width=20),
            beam_repair_drawing,
            exhaustive_search_drawing,
        ]
        for task in (task_5x5_cross_mercury(), task_3x3_cross()):
            with self.subTest(task=task.task_id):
                audit = audit_task(task)
                shares = [
                    verify_drawing(task, fn(task)).rules_satisfied
                    / audit.rules_total for fn in drawings]
                self.assertAlmostEqual(audit.shortcut_gain, max(shares))
                # Every named baseline's field is present in
                # the audit record.
                record = audit.to_dict()
                for name in BASELINE_NAMES:
                    self.assertIn(f"{name}_rules_satisfied", record)
                    self.assertIn(f"{name}_verdict", record)


class TestTemplateBaseline(unittest.TestCase):
    def test_template_cells_cross(self):
        cells = template_cells("cross", 5, 5)
        self.assertEqual(len(cells), 9)
        self.assertIn((2, 2), cells)
        self.assertNotIn((0, 0), cells)

    def test_template_cells_every_family(self):
        for kind in SHAPE_KINDS:
            cells = template_cells(kind, 5, 5)
            self.assertTrue(cells, kind)
            self.assertTrue(all(0 <= x < 5 and 0 <= y < 5
                                for (x, y) in cells), kind)

    def test_template_on_mercury_task(self):
        # Centred cross in the first colour/symbol: satisfies
        # only the exclusion rule (the cross avoids (1,4)).
        task = task_5x5_cross_mercury()
        result = verify_drawing(task, template_drawing(task))
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.rules_satisfied, 1)
        self.assertEqual(result.rules_total, 3)


class TestAudit(unittest.TestCase):
    def test_audit_mercury_task(self):
        # The audit catches the local strategy: the greedy
        # baseline captures 2/3 of the rules with no global
        # planning at all (gain 2/3), while its verdict stays 0.
        task = task_5x5_cross_mercury()
        audit = audit_task(task)
        self.assertEqual(audit.task_id, task.task_id)
        self.assertTrue(audit.has_global_rule)
        self.assertEqual(audit.greedy_verdict, 0.0)
        self.assertEqual(audit.greedy_rules_satisfied, 2)
        self.assertEqual(audit.template_verdict, 0.0)
        self.assertEqual(audit.template_rules_satisfied, 1)
        self.assertEqual(audit.local_search_verdict, 0.0)
        self.assertEqual(audit.local_search_rules_satisfied, 2)
        # Round 5 baselines reach the same 2/3 on the Mercury
        # task (measured): lookahead+repair 2, beam-8 2,
        # beam-4+repair 2, exhaustive 1 (its budget-limited
        # DFS finds only 1 rule on this 5x5 task). The gain
        # stays 2/3 and the task is not shortcut-solvable.
        self.assertEqual(audit.lookahead_rules_satisfied, 2)
        self.assertEqual(audit.beam8_rules_satisfied, 2)
        self.assertEqual(audit.beam_repair_rules_satisfied, 2)
        self.assertEqual(audit.exhaustive_rules_satisfied, 1)
        self.assertEqual(audit.rules_total, 3)
        self.assertAlmostEqual(audit.shortcut_gain, 2 / 3)
        self.assertFalse(audit.shortcut_solves)

    def test_audit_count_task_gain_is_local_search_half(self):
        # Round 3 asserted gain 0.0 here (greedy 0/2, template
        # 0/2). Round 4: the strengthened audit measures what
        # local search captures -- beam-4 / repair reach 1/2
        # rules on this task, so the honest gain is 1/2, not 0.
        # The greedy and template baselines themselves are
        # unchanged (still 0/2 each).
        audit = audit_task(task_3x3_cross())
        self.assertEqual(audit.greedy_rules_satisfied, 0)
        self.assertEqual(audit.template_rules_satisfied, 0)
        self.assertEqual(audit.local_search_rules_satisfied, 1)
        # Round 5 baselines on this task (measured): none beats
        # 1/2 -- lookahead+repair 1, beam-8 1, beam-4+repair 1,
        # exhaustive 1 (its budget-limited DFS reaches only the
        # single-blue drawing within budget). Gain stays 1/2.
        self.assertEqual(audit.lookahead_rules_satisfied, 1)
        self.assertEqual(audit.beam8_rules_satisfied, 1)
        self.assertEqual(audit.beam_repair_rules_satisfied, 1)
        self.assertEqual(audit.exhaustive_rules_satisfied, 1)
        self.assertAlmostEqual(audit.shortcut_gain, 1 / 2)
        self.assertFalse(audit.shortcut_solves)

    def test_flag_model(self):
        task = task_5x5_cross_mercury()
        audit = audit_task(task)
        # Mercury's own cross SOLVES the old task: it beats the
        # baselines, so it is not flagged.
        solver = verify_drawing(task, mercury_write101_drawing())
        self.assertEqual(solver.verdict, 1.0)
        self.assertFalse(flag_model(solver, audit))
        # The empty drawing does no better than the baselines:
        # flagged.
        empty = verify_drawing(task, Drawing.empty(5, 5))
        self.assertEqual(empty.verdict, 0.0)
        self.assertTrue(flag_model(empty, audit))
        # A one-cell recolour mutant matches the greedy baseline
        # exactly (2/3 rules, verdict 0): flagged.
        mutant = Drawing.from_cells(
            5, 5,
            [Block(b.x, b.y,
                   "blue" if (b.x, b.y) == (0, 0) else b.color,
                   b.symbol)
             for b in task.ideal.filled_cells()])
        mid = verify_drawing(task, mutant)
        self.assertEqual(mid.verdict, 0.0)
        self.assertEqual(mid.rules_satisfied, 2)
        self.assertTrue(flag_model(mid, audit))


class TestRelabel(unittest.TestCase):
    def test_variant_ideal_verifies_and_original_does_not(self):
        task = task_3x3_cross()
        variant = relabel_task(task, seed=7)
        self.assertNotEqual(variant.task_id, task.task_id)
        self.assertFalse(variant.ideal == task.ideal)
        self.assertEqual(
            verify_drawing(variant, variant.ideal).verdict, 1.0)
        self.assertEqual(
            verify_drawing(variant, task.ideal).verdict, 0.0)
        # Same structure: same filled positions, same rule kinds.
        self.assertEqual(
            sorted((b.x, b.y) for b in variant.ideal.filled_cells()),
            sorted((b.x, b.y) for b in task.ideal.filled_cells()))
        self.assertEqual([r.kind for r in variant.rules],
                         [r.kind for r in task.rules])
        # Labels are a permutation of the originals, actually moved.
        self.assertEqual(sorted(variant.allowed_symbols),
                         sorted(task.allowed_symbols))
        self.assertEqual(sorted(variant.allowed_colors),
                         sorted(task.allowed_colors))
        self.assertNotEqual(variant.allowed_symbols,
                            task.allowed_symbols)

    def test_drop_is_one_for_label_memorized_answer(self):
        task = task_3x3_cross()
        variant = relabel_task(task, seed=7)
        original = verify_drawing(task, task.ideal)
        on_variant = verify_drawing(variant, task.ideal)
        self.assertEqual(
            shortcut_removed_drop(original, on_variant), 1.0)

    def test_different_seeds_give_different_variants(self):
        task = task_3x3_cross()
        a = relabel_task(task, seed=7)
        b = relabel_task(task, seed=8)
        self.assertNotEqual(a.task_id, b.task_id)
        self.assertNotEqual(a.ideal, b.ideal)

    def test_relabel_preserves_unique_flag(self):
        task = generate_task(seed=202, width=5, height=5)
        self.assertTrue(task.unique)
        variant = relabel_task(task, seed=3)
        self.assertTrue(variant.unique)
        self.assertEqual(
            verify_drawing(variant, variant.ideal).verdict, 1.0)


def _count_task_b():
    """The second task of the §H2 aggregation witness: a 3x3
    cross ideal in red '#', with two count rules (red == 5,
    # == 5). The template fills exactly the cross in the first
    colour/symbol, so it scores 2/2; the greedy fills every
    non-excluded cell (8 cells) with the first value, so it
    scores 0/2. Together with the W4 port (greedy 2/2,
    template 0/2) this gives per-baseline shares greedy
    (1,0), template (0,1)."""
    ideal = Drawing.from_cells(3, 3, [
        Block(1, 0, "red", "#"),
        Block(0, 1, "red", "#"),
        Block(1, 1, "red", "#"),
        Block(2, 1, "red", "#"),
        Block(1, 2, "red", "#"),
    ])
    return Task(
        task_id="witness-B", seed=0, width=3, height=3,
        shape_kind="cross", symbol_mode="constrained",
        allowed_symbols=("#",), allowed_colors=("red",),
        rules=(
            rule("count", target="color", value="red", n="5",
                 op="=="),
            rule("count", target="symbol", value="#", n="5",
                 op="=="),
        ),
        ideal=ideal, description="", prompt="")


class TestGainAggregation(unittest.TestCase):
    """Round 6 -- verification §H2: the engine's X uses
    sum-of-maxes while the Bridge's checked keystone hX uses
    max-of-sums. This test reproduces the witness against the
    CURRENT engine, on real tasks through the real audit code,
    and pins the ONE aggregation: sum-of-maxes.

    Witness tasks: A = W4 port (greedy 2/2, template 0/2),
    B = count task above (greedy 0/2, template 2/2). So
    per-baseline shares are greedy (1,0), template (0,1):
    sum-of-maxes = 1 + 1 = 2, max-of-sums = max(1, 1) = 1.
    A measured spec of 3/2 passes the engine's X (<= 2) and
    fails a max-of-sums keystone (> 1) -- the two thresholds
    decide premise X differently, so the Bridge must be
    checked against the summed form."""

    def test_witness_shares(self):
        a, b = w4_port_task(), _count_task_b()
        for task in (a, b):
            self.assertEqual(
                verify_drawing(task, task.ideal).verdict, 1.0)
        shares = {}
        for name, fn in (("greedy", greedy_local_drawing),
                         ("template", template_drawing)):
            shares[name] = (
                verify_drawing(a, fn(a)).rules_satisfied
                / len(a.rules),
                verify_drawing(b, fn(b)).rules_satisfied
                / len(b.rules))
        self.assertEqual(shares["greedy"], (1.0, 0.0))
        self.assertEqual(shares["template"], (0.0, 1.0))

    def test_family_gain_is_sum_of_maxes(self):
        from engine.shortcut_audit import (
            baseline_rule_shares, family_audit_gain)
        a, b = w4_port_task(), _count_task_b()
        # Per-task gain = max over the nine baselines, from the
        # same shares audit_task uses: single source.
        for task in (a, b):
            self.assertAlmostEqual(
                audit_task(task).shortcut_gain,
                max(baseline_rule_shares(task).values()))
        # Family gain = SUM over tasks of per-task gains: 2.0.
        self.assertAlmostEqual(family_audit_gain([a, b]), 2.0)
        self.assertAlmostEqual(
            family_audit_gain([a, b]),
            audit_task(a).shortcut_gain
            + audit_task(b).shortcut_gain)
        # Max-of-sums -- the aggregation the engine does NOT
        # use -- gives 1.0 on the same shares: the two
        # aggregations disagree on this witness.
        greedy_total = sum(
            baseline_rule_shares(t)["greedy"] for t in (a, b))
        template_total = sum(
            baseline_rule_shares(t)["template"] for t in (a, b))
        self.assertAlmostEqual(
            max(greedy_total, template_total), 1.0)
        self.assertNotEqual(family_audit_gain([a, b]),
                           max(greedy_total, template_total))

    def test_spec_three_halves_passes_engine_x(self):
        from engine.held_out import measure_held_out
        from engine.shortcut_audit import family_audit_gain
        a, b = w4_port_task(), _count_task_b()
        # Round 7, §R30: measure_held_out enforces EQUAL
        # lengths -- the old call passed held_out=[a] against
        # issued=[a, b], exactly the unequal-size run the Lean
        # biconditional cannot be applied to. The held-out
        # family is [a, b] now; the empty solver still scores
        # 0 on both, so the spec assertions are unchanged.
        measurement = measure_held_out(
            lambda task: Drawing.from_cells(
                task.width, task.height, []),
            issued=[a, b], held_out=[a, b])
        # measure_held_out's gain total IS family_audit_gain:
        # it computes no aggregation of its own.
        self.assertAlmostEqual(
            measurement.audit_gain_total, family_audit_gain([a, b]))
        self.assertAlmostEqual(measurement.audit_gain_total, 2.0)
        # A spec of 3/2 passes the engine's X (0 <= 3/2 <= 2).
        self.assertTrue(0.0 <= 1.5 <= measurement.audit_gain_total)
        # NOTE (Round 7): on THIS pair the max-of-sums
        # threshold is 2.0 as well now -- beam-20 and
        # exhaustive each total 2.0, so the two aggregations
        # agree here (the red6_fix_boundary case: beam-20
        # dominates pointwise). The spec that passes one
        # threshold and fails the other moved to the (302, 303)
        # pair -- see TestR31Loosening.

    def test_live_mismatch_on_generated_tasks(self):
        # The Round 6 live pair (A = seed 112 from the issued
        # family spec, solved by exhaustive ONLY; B = seed 209,
        # 5x5 rectangle_solid count/percentage, solved by
        # beam-8 ONLY). Round 7: the disagreement on THIS pair
        # is CLOSED by the wider beams -- beam-20 scores 1.0 on
        # BOTH tasks (asserted below), so it dominates
        # pointwise and the two aggregations agree at 2.0
        # (the red6_fix_boundary case, live). The pair is kept
        # as the boundary instance; the disagreement itself
        # moved to the (302, 303) pair -- see TestR31Loosening.
        from engine.held_out import ISSUED_FAMILY_SPEC
        from engine.shortcut_audit import family_audit_gain
        spec5 = {"width": 5, "height": 5,
                 "shape_kind": "rectangle_solid",
                 "rule_kinds": ("count", "percentage"),
                 "n_rules": 4, "symbol_mode": "constrained",
                 "colors": ("red", "blue"), "symbols": ("-", "*")}
        a = generate_task(seed=112, unique_loop=False,
                          **ISSUED_FAMILY_SPEC)
        b = generate_task(seed=209, unique_loop=False, **spec5)
        au_a, au_b = audit_task(a), audit_task(b)
        self.assertEqual(au_a.task_id, "T00000070-cross-count-percentage-N")
        self.assertEqual(
            au_b.task_id,
            "T000000d1-rectangle_solid-count-equal_division-percentage-N")
        fields = {name: f"{name}_rules_satisfied"
                  for name in BASELINE_NAMES}
        shares_a = {name: getattr(au_a, fields[name]) / au_a.rules_total
                    for name in BASELINE_NAMES}
        shares_b = {name: getattr(au_b, fields[name]) / au_b.rules_total
                    for name in BASELINE_NAMES}
        self.assertAlmostEqual(shares_a["exhaustive"], 1.0)
        self.assertAlmostEqual(shares_a["beam8"], 2 / 3)
        self.assertAlmostEqual(shares_b["beam8"], 1.0)
        self.assertAlmostEqual(shares_b["exhaustive"], 0.8)
        # Beam-20 solves both tasks: it dominates pointwise,
        # so sum-of-maxes == max-of-sums == 2.0 here.
        self.assertAlmostEqual(shares_a["beam20"], 1.0)
        self.assertAlmostEqual(shares_b["beam20"], 1.0)
        self.assertAlmostEqual(family_audit_gain([a, b]), 2.0)
        totals = {name: shares_a[name] + shares_b[name]
                  for name in BASELINE_NAMES}
        self.assertAlmostEqual(max(totals.values()), 2.0)
        self.assertAlmostEqual(totals["beam20"], 2.0)
        self.assertAlmostEqual(family_audit_gain([a, b]),
                               max(totals.values()))


def _count6_task():
    """Count-only task ([CountEq 6], 6): 6x1, count # == 6.
    Greedy, template and exhaustive score 1.0; every beam
    (4/8/16/20), both local searches and beam+repair score 0 --
    the count rule gives NO gradient until all 6 cells are
    filled (red §R33: beam-w misses ([CountEq n], n) for
    w < 2^(n-1); the local searches' per-cell greedy choice
    has the same blindness here)."""
    ideal = Drawing.from_cells(6, 1, [
        Block(x=x, y=0, color="red", symbol="#") for x in range(6)])
    return Task(
        task_id="count6", seed=0, width=6, height=1,
        shape_kind="line", symbol_mode="constrained",
        allowed_symbols=("#",), allowed_colors=("red",),
        rules=(rule("count", target="symbol", value="#", n="6",
                    op="=="),),
        ideal=ideal, description="", prompt="")


class TestR31Loosening(unittest.TestCase):
    """Round 7 -- red §R31, reproduced against the CURRENT
    engine on real tasks through the real audit code, with the
    NINE baselines. The coordinator's binding decision: KEEP
    sum-of-maxes as the ONE aggregation everywhere; this class
    pins the boundary and the quantified loosening so the
    decision stays honest and checkable.

    The §H2 witness pair (W4 port + count task, gains (1,0) /
    (0,1)) NO LONGER separates the aggregations: beam-20 and
    exhaustive each total 2.0 on it, so it is a boundary case
    now (see test_live_mismatch_on_generated_tasks). The
    separation moved to a fresh generated pair, seeds 302/303,
    found by scanning seeds 300-315 for a pair whose per-task
    winner varies and no single baseline covers: 302's winner
    is local-search (5/6), 303's winner is beam-20 (1.0);
    sum-of-maxes 11/6, max-of-sums 5/3 (beam-20). The gap
    grows linearly with K copies of the pair -- the loosening,
    measured, not asserted.
    """

    def _pair_302_303(self):
        from engine.shortcut_audit import baseline_rule_shares
        a = generate_task(seed=302, width=5, height=5,
                          unique_loop=False)
        b = generate_task(seed=303, width=5, height=5,
                          unique_loop=False)
        return a, b, baseline_rule_shares(a), baseline_rule_shares(b)

    def test_pair_302_303_disagrees(self):
        # Exact measured shares (fractions, not floats):
        # 302 (6 rules): local-search 5/6 wins; 303 (3 rules):
        # beam-20 1.0 wins. The winner VARIES across tasks.
        from engine.shortcut_audit import family_audit_gain
        a, b, sa, sb = self._pair_302_303()
        self.assertEqual(a.task_id,
                         "T0000012e-ring-adjacency_ban-count-equal_division-position-N")
        self.assertEqual(b.task_id,
                         "T0000012f-irregular-count-mixed-symmetry-N")
        self.assertAlmostEqual(sa["local_search"], 5 / 6)
        self.assertAlmostEqual(sb["beam20"], 1.0)
        self.assertAlmostEqual(max(sa.values()), 5 / 6)
        self.assertAlmostEqual(max(sb.values()), 1.0)
        # Sum-of-maxes 11/6 vs max-of-sums 5/3: the two
        # aggregations decide premise X differently here.
        self.assertAlmostEqual(family_audit_gain([a, b]), 11 / 6)
        totals = {k: sa[k] + sb[k] for k in sa}
        self.assertAlmostEqual(max(totals.values()), 5 / 3)
        self.assertAlmostEqual(totals["beam20"], 5 / 3)
        self.assertNotEqual(family_audit_gain([a, b]),
                           max(totals.values()))

    def test_frankenstein_no_single_baseline_achieves_gain(self):
        # red6_sumMax_frankenstein, engine side: each baseline
        # totals at most 5/3 while the audit credits 11/6 --
        # NO single baseline achieves what the audit reports.
        # The credited gain is the gain of a committee that
        # exists only task by task, never as one procedure.
        from engine.shortcut_audit import family_audit_gain
        a, b, sa, sb = self._pair_302_303()
        gain = family_audit_gain([a, b])
        totals = {k: sa[k] + sb[k] for k in sa}
        self.assertAlmostEqual(gain, 11 / 6)
        for name, total in totals.items():
            with self.subTest(baseline=name):
                self.assertLessEqual(total, 5 / 3)
                self.assertLess(total, gain)
        self.assertAlmostEqual(max(totals.values()), 5 / 3)

    def test_k_copies_scale_the_gap(self):
        # red6_fix_loosens_unbounded, engine side: K copies of
        # the pair scale BOTH aggregations linearly, so the gap
        # K/6 grows without bound with the family. A spec
        # K*5/3 + 1/12 sits inside the gap: it PASSES the
        # sum-of-maxes threshold K*11/6 and FAILS the
        # max-of-sums threshold K*5/3, for every K tested.
        from engine.shortcut_audit import family_audit_gain
        a, b, sa, sb = self._pair_302_303()
        base_totals = {k: sa[k] + sb[k] for k in sa}
        for k in (1, 2, 3):
            with self.subTest(k=k):
                family = [a, b] * k
                gain = family_audit_gain(family)
                max_of_sums = k * max(base_totals.values())
                self.assertAlmostEqual(gain, k * 11 / 6)
                self.assertAlmostEqual(max_of_sums, k * 5 / 3)
                self.assertAlmostEqual(gain - max_of_sums, k / 6)
                spec = k * 5 / 3 + 1 / 12
                self.assertTrue(0.0 <= spec <= gain)
                self.assertFalse(0.0 <= spec <= max_of_sums)

    def test_dominance_boundary_w4_count6(self):
        # red6_fix_boundary, engine side: greedy AND exhaustive
        # dominate pointwise -- each one's per-task gain is >=
        # every other baseline's on EVERY task (ties allowed) --
        # so sum-of-maxes EQUALS max-of-sums (2.0) here. They
        # are the only dominators: template fails on W4
        # (0 < 1) and the beams + local searches fail on
        # count-6 (0 < 1).
        from engine.shortcut_audit import (
            baseline_rule_shares, family_audit_gain)
        w4 = w4_port_task()
        c6 = _count6_task()
        sw, sc = baseline_rule_shares(w4), baseline_rule_shares(c6)
        for name in ("greedy", "exhaustive"):
            with self.subTest(baseline=name):
                for other in BASELINE_NAMES:
                    self.assertGreaterEqual(sw[name], sw[other])
                    self.assertGreaterEqual(sc[name], sc[other])
        for name in BASELINE_NAMES:
            if name in ("greedy", "exhaustive"):
                continue
            with self.subTest(baseline=name):
                self.assertTrue(sw[name] < sw["greedy"]
                                or sc[name] < sc["greedy"])
        self.assertAlmostEqual(family_audit_gain([w4, c6]), 2.0)
        totals = {k: sw[k] + sc[k] for k in sw}
        self.assertAlmostEqual(max(totals.values()), 2.0)
        self.assertAlmostEqual(totals["greedy"], 2.0)
        self.assertAlmostEqual(totals["exhaustive"], 2.0)
        self.assertAlmostEqual(family_audit_gain([w4, c6]),
                               max(totals.values()))

    def test_single_aggregation_in_measure_held_out(self):
        # Task 1(b): audit_task / family_audit_gain /
        # measure_held_out all use the SAME sum-of-maxes
        # definition -- the measured gain total on the
        # (302, 303) pair equals family_audit_gain, which
        # equals the sum of the per-task audit gains.
        from engine.held_out import measure_held_out
        from engine.shortcut_audit import family_audit_gain
        a, b, _, _ = self._pair_302_303()
        m = measure_held_out(
            lambda task: Drawing.from_cells(
                task.width, task.height, []),
            issued=[a, b], held_out=[a, b])
        self.assertAlmostEqual(m.audit_gain_total, 11 / 6)
        self.assertAlmostEqual(
            m.audit_gain_total, family_audit_gain([a, b]))
        self.assertAlmostEqual(
            m.audit_gain_total,
            audit_task(a).shortcut_gain
            + audit_task(b).shortcut_gain)


def _r29_port(task_id, n, rules, filled):
    """One R29 witness as an engine task (Bool -> engine port:
    1 colour, 1 symbol '#'; True = filled (red, '#'), False =
    empty; Has k = position pin on (k,0); NotHas k = exclusion
    on (k,0); CountEq k = count(symbol #) == k)."""
    ideal = Drawing.from_cells(n, 1, [
        Block(x=x, y=0, color="red", symbol="#") for x in filled])
    return Task(
        task_id=task_id, seed=0, width=n, height=1,
        shape_kind="line", symbol_mode="constrained",
        allowed_symbols=("#",), allowed_colors=("red",),
        rules=tuple(rules), ideal=ideal, description="", prompt="")


def _r29_ports():
    return {
        "R29a": _r29_port(
            "R29a", 7,
            [rule("position", x="4", y="0", color="red",
                  symbol="#"),
             rule("count", target="symbol", value="#", n="3",
                  op="==")],
            filled=(0, 1, 4)),
        "R29b": _r29_port(
            "R29b", 3,
            [rule("count", target="symbol", value="#", n="3",
                  op="==")],
            filled=(0, 1, 2)),
        "R29c": _r29_port(
            "R29c", 5,
            [rule("position", x="4", y="0", color="red",
                  symbol="#"),
             rule("count", target="symbol", value="#", n="3",
                  op="==")],
            filled=(0, 1, 4)),
        "R29d": _r29_port(
            "R29d", 6,
            [rule("exclusion", x0="0", y0="0", x1="0", y1="0"),
             rule("count", target="symbol", value="#", n="5",
                  op="==")],
            filled=(1, 2, 3, 4, 5)),
        "R29e": _r29_port(
            "R29e", 4,
            [rule("position", x="2", y="0", color="red",
                  symbol="#"),
             rule("count", target="symbol", value="#", n="2",
                  op="==")],
            filled=(0, 2)),
    }


class TestR29Ports(unittest.TestCase):
    """Round 6 -- red §R29, reproduced against the CURRENT
    engine before closing. Each port first reproduces the
    Bool-model miss mechanism on the relevant baselines, then
    asserts the CURRENT 9-baseline audit closes it (gain 1.0)
    -- the miss was against an audit WITHOUT the baseline that
    now covers it, or against the union that lacked the
    exhaustive baseline. Brute force is the exhaustive
    baseline with a 100k node budget (2^n leaves here, so the
    budget never binds)."""

    def test_r29a_lookahead_solves_while_old_baselines_miss(self):
        task = _r29_ports()["R29a"]
        self.assertEqual(
            verify_drawing(task, task.ideal).verdict, 1.0)
        # The miss mechanism: lookahead+repair SOLVES (2/2)
        # while every Round 4 baseline scores 1/2.
        self.assertEqual(
            verify_drawing(task,
                           lookahead_repair_drawing(task))
            .rules_satisfied, 2)
        for fn in (greedy_local_drawing, template_drawing,
                   local_search_drawing,
                   lambda t: beam_search_drawing(t, width=4),
                   lambda t: beam_search_drawing(t, width=8),
                   beam_repair_drawing):
            self.assertEqual(
                verify_drawing(task, fn(task)).rules_satisfied, 1)
        # Closed: lookahead+repair IS a landed baseline now.
        self.assertAlmostEqual(audit_task(task).shortcut_gain, 1.0)

    def test_r29b_lookahead_itself_misses(self):
        task = _r29_ports()["R29b"]
        self.assertEqual(
            verify_drawing(task, task.ideal).verdict, 1.0)
        # The miss mechanism: lookahead+repair scores 0/1 while
        # brute force solves -- the proposed fix is itself
        # incomplete (and beam-1/beam-2 also miss 0/1 here).
        self.assertEqual(
            verify_drawing(task,
                           lookahead_repair_drawing(task))
            .rules_satisfied, 0)
        self.assertEqual(
            verify_drawing(task, beam_search_drawing(task, width=1))
            .rules_satisfied, 0)
        self.assertEqual(
            verify_drawing(task, beam_search_drawing(task, width=2))
            .rules_satisfied, 0)
        self.assertEqual(
            verify_drawing(
                task, exhaustive_search_drawing(task, node_budget=100000))
            .rules_satisfied, 1)
        # Closed: the audit's OTHER baselines solve it (greedy,
        # template, local-search, beam-4, beam-8, exhaustive).
        self.assertAlmostEqual(audit_task(task).shortcut_gain, 1.0)

    def test_r29c_union_miss_closed_by_exhaustive(self):
        task = _r29_ports()["R29c"]
        self.assertEqual(
            verify_drawing(task, task.ideal).verdict, 1.0)
        # The miss mechanism: every NON-exhaustive baseline
        # scores 1/2 -- the union audit red wrote (landed +
        # lookahead+repair + beam-8 + beam-4+repair) misses.
        for fn in (greedy_local_drawing, template_drawing,
                   local_search_drawing, lookahead_repair_drawing,
                   lambda t: beam_search_drawing(t, width=4),
                   lambda t: beam_search_drawing(t, width=8),
                   beam_repair_drawing):
            self.assertEqual(
                verify_drawing(task, fn(task)).rules_satisfied, 1)
        self.assertEqual(
            verify_drawing(
                task, exhaustive_search_drawing(task, node_budget=100000))
            .rules_satisfied, 2)
        # Closed: the landed audit's exhaustive baseline --
        # which red's union lacked -- solves it 2/2.
        audit = audit_task(task)
        self.assertEqual(audit.exhaustive_rules_satisfied, 2)
        self.assertAlmostEqual(audit.shortcut_gain, 1.0)

    def test_r29d_beam8_misses_w8(self):
        task = _r29_ports()["R29d"]
        self.assertEqual(
            verify_drawing(task, task.ideal).verdict, 1.0)
        # The miss mechanism: beam-8 scores 1/2 while brute
        # force solves; beam-16 (outside the class) solves.
        self.assertEqual(
            verify_drawing(task, beam_search_drawing(task, width=8))
            .rules_satisfied, 1)
        self.assertEqual(
            verify_drawing(task, beam_search_drawing(task, width=16))
            .rules_satisfied, 2)
        self.assertEqual(
            verify_drawing(
                task, exhaustive_search_drawing(task, node_budget=100000))
            .rules_satisfied, 2)
        # Closed: the greedy AND the exhaustive baselines solve
        # it, so the audit gain is 1.0.
        audit = audit_task(task)
        self.assertEqual(audit.greedy_rules_satisfied, 2)
        self.assertEqual(audit.exhaustive_rules_satisfied, 2)
        self.assertAlmostEqual(audit.shortcut_gain, 1.0)

    def test_r29e_beam_width_nonmonotone(self):
        task = _r29_ports()["R29e"]
        self.assertEqual(
            verify_drawing(task, task.ideal).verdict, 1.0)
        # The non-monotonicity, reproduced exactly in the
        # engine: beam-1 SOLVES (2/2) while beam-2 MISSES (1/2).
        self.assertEqual(
            verify_drawing(task, beam_search_drawing(task, width=1))
            .rules_satisfied, 2)
        self.assertEqual(
            verify_drawing(task, beam_search_drawing(task, width=2))
            .rules_satisfied, 1)
        # Closed anyway: the gain is the max over the baselines
        # the audit contains (local-search, lookahead, beam-4,
        # beam-8, exhaustive all solve it), so width
        # non-monotonicity does not create a gain miss.
        self.assertAlmostEqual(audit_task(task).shortcut_gain, 1.0)

    def test_r29f_every_power_of_two_beam_width_misses(self):
        # R29f (proved for powers of 2): beam-(2^p) misses
        # ([CountEq (p+2)], p+2) while brute force solves it.
        # The beam invariant is that on a CountEq-only task the
        # beam orders candidates purely by the stable tie order
        # (the count rule cannot be satisfied early), so the
        # solution prefix -- last in tie order -- is pruned
        # before the final cell. In the engine each beam-(2^p)
        # scores 0/1 here, while the audit gain is 1.0 (greedy
        # and template fill every cell, completing the count).
        for p in range(5):
            n = p + 2
            with self.subTest(p=p):
                ideal = Drawing.from_cells(n, 1, [
                    Block(x=x, y=0, color="red", symbol="#")
                    for x in range(n)])
                task = Task(
                    task_id=f"R29f-p{p}", seed=0, width=n, height=1,
                    shape_kind="line", symbol_mode="constrained",
                    allowed_symbols=("#",), allowed_colors=("red",),
                    rules=(rule("count", target="symbol", value="#",
                                n=str(n), op="=="),),
                    ideal=ideal, description="", prompt="")
                self.assertEqual(
                    verify_drawing(task, task.ideal).verdict, 1.0)
                self.assertEqual(
                    verify_drawing(
                        task, beam_search_drawing(task, width=2 ** p))
                    .rules_satisfied, 0)
                self.assertEqual(
                    verify_drawing(
                        task, exhaustive_search_drawing(
                            task, node_budget=100000))
                    .rules_satisfied, 1)
                self.assertAlmostEqual(
                    audit_task(task).shortcut_gain, 1.0)


def _count12_task():
    """The count-12 boundary witness (Round 6): 13x1, count # ==
    12 + position (12,0) red #. Ideal: cells 1..12 filled (12
    cells), cell 0 empty. The count rule gives NO gradient
    until exactly 12 cells are filled, so whole-drawing count
    planning is needed -- outside the named strategy class by
    design."""
    ideal = Drawing.from_cells(13, 1, [
        Block(x=x, y=0, color="red", symbol="#")
        for x in range(1, 13)])
    return Task(
        task_id="count12", seed=0, width=13, height=1,
        shape_kind="line", symbol_mode="constrained",
        allowed_symbols=("#",), allowed_colors=("red",),
        rules=(
            rule("count", target="symbol", value="#", n="12",
                 op="=="),
            rule("position", x="12", y="0", color="red",
                 symbol="#"),
        ),
        ideal=ideal, description="", prompt="")


class TestCount12Witness(unittest.TestCase):
    """Round 6 -- the R29 boundary that REMAINS, named rather
    than hidden: on the count-12 task the current audit misses
    (gain 0.5) while brute force solves (2/2). The miss is
    OUTSIDE the named strategy class: every no-global-planning
    baseline caps at 1/2 (the position rule only), and the
    first solving leaf in the exhaustive DFS order is the
    4096th leaf (0-indexed 4095; verification Round 6 replica)
    -- past the 3000-node budget. The audit is still
    CORRECT about its own class: the gain equals the max over
    exactly the nine named drawings. A baseline that planned
    counts globally would be a global planner, not a shortcut,
    so this miss is the recorded boundary of the claim."""

    def test_all_landed_baselines_cap_at_half(self):
        task = _count12_task()
        self.assertEqual(
            verify_drawing(task, task.ideal).verdict, 1.0)
        # Round 7: beam-16 and beam-20 cap at 1/2 here too
        # (measured) -- the count rule gives no gradient until
        # exactly 12 cells are filled, so the wider beams prune
        # the solving prefix before the last cell, exactly as
        # beam-8 does. The boundary witness survives the
        # wider class.
        for fn in (greedy_local_drawing, template_drawing,
                   local_search_drawing, lookahead_repair_drawing,
                   lambda t: beam_search_drawing(t, width=8),
                   lambda t: beam_search_drawing(t, width=16),
                   lambda t: beam_search_drawing(t, width=20),
                   beam_repair_drawing, exhaustive_search_drawing):
            with self.subTest(baseline=fn):
                self.assertEqual(
                    verify_drawing(task, fn(task)).rules_satisfied, 1)

    def test_audit_gain_is_half_while_brute_force_solves(self):
        task = _count12_task()
        audit = audit_task(task)
        self.assertAlmostEqual(audit.shortcut_gain, 0.5)
        self.assertFalse(audit.shortcut_solves)
        brute = verify_drawing(
            task, exhaustive_search_drawing(task, node_budget=100000))
        self.assertEqual(brute.rules_satisfied, 2)
        self.assertEqual(brute.verdict, 1.0)

    def test_gain_is_exactly_the_named_class_on_count12(self):
        # Even where the audit misses, it is exact about its
        # own class: gain = max over exactly the nine drawings.
        from engine.shortcut_audit import baseline_rule_shares
        task = _count12_task()
        audit = audit_task(task)
        self.assertAlmostEqual(
            audit.shortcut_gain,
            max(baseline_rule_shares(task).values()))


class TestSeed402Fixed(unittest.TestCase):
    """Round 7 -- the seed-402 live miss is FIXED, not restated:
    on the fresh generated task (verification's Round 6 sweep,
    seed 402, 5x5 ring, 4 rules) the Round 6 audit best was 2/4
    (gain 0.5, solves=False) while beam-16 scored 3/4 and
    beam-20 SOLVED 4/4. Beam-16 and beam-20 are landed
    baselines now, so the audit catches the task: best 4/4,
    gain 1.0, solves True. The old numbers are recorded here
    as the fixed miss, not forgotten. The class boundary moves
    to widths <= 20 -- and the proved limitation stands (red
    §R33: for EVERY w < 2^(n-1) some task beam-w misses), so
    the next fresh seed can always exhibit a wider-beam miss
    outside the class."""

    def test_seed_402_audit_now_solves(self):
        task = generate_task(seed=402, width=5, height=5,
                             unique_loop=False)
        audit = audit_task(task)
        self.assertEqual(audit.rules_total, 4)
        best = max(audit.greedy_rules_satisfied,
                   audit.template_rules_satisfied,
                   audit.local_search_rules_satisfied,
                   audit.lookahead_rules_satisfied,
                   audit.beam8_rules_satisfied,
                   audit.beam16_rules_satisfied,
                   audit.beam20_rules_satisfied,
                   audit.beam_repair_rules_satisfied,
                   audit.exhaustive_rules_satisfied)
        self.assertEqual(best, 4)
        self.assertAlmostEqual(audit.shortcut_gain, 1.0)
        self.assertTrue(audit.shortcut_solves)

    def test_seed_402_beam16_scores_three_beam20_solves(self):
        # The Round 6 measured numbers, pinned: beam-16 3/4,
        # beam-20 4/4 (verdict 1.0). Both widths are in the
        # named class now (BASELINE_NAMES).
        self.assertIn("beam16", BASELINE_NAMES)
        self.assertIn("beam20", BASELINE_NAMES)
        task = generate_task(seed=402, width=5, height=5,
                             unique_loop=False)
        beam16 = verify_drawing(
            task, beam_search_drawing(task, width=16))
        self.assertEqual(beam16.rules_satisfied, 3)
        beam20 = verify_drawing(
            task, beam_search_drawing(task, width=20))
        self.assertEqual(beam20.rules_satisfied, 4)
        self.assertEqual(beam20.verdict, 1.0)
        audit = audit_task(task)
        self.assertEqual(audit.beam16_rules_satisfied, 3)
        self.assertEqual(audit.beam20_rules_satisfied, 4)
        self.assertEqual(audit.beam20_verdict, 1.0)


class TestSeed400OutsideClass(unittest.TestCase):
    """Round 8 -- seed 400 is a NAMED LIMIT, not a fix: on the
    fresh generated task (verification's Round 7 sweep, seed
    400, 5x5 ring, 6 rules) the audit best is 4/6 (gain 2/3)
    while beam-32 scores 5/6 -- outside the named class
    (widths <= 20). DECISION: record the miss as the named
    limit, do NOT add beam-32. Adding a width moves the
    boundary (8 -> 20 for seed 402; 20 -> 32 for seed 400)
    without removing it -- Lean proves every width has a
    witness (red §R33, red6_beam_width_general_n) -- and
    beam-64 also scores 5/6 here, so doubling the width
    again does not close this seed either. A miss outside
    the class is a miss the audit does not claim to cover,
    not an audit bug (see engine/shortcut_audit.py, "THE
    CLASS BOUNDARY, NAMED", and
    research/radical-engine-design.md §10e/§10f)."""

    def test_seed_400_audit_best_four_beam32_five(self):
        task = generate_task(seed=400, width=5, height=5,
                             unique_loop=False)
        audit = audit_task(task)
        self.assertEqual(audit.rules_total, 6)
        best = max(audit.greedy_rules_satisfied,
                   audit.template_rules_satisfied,
                   audit.local_search_rules_satisfied,
                   audit.lookahead_rules_satisfied,
                   audit.beam8_rules_satisfied,
                   audit.beam16_rules_satisfied,
                   audit.beam20_rules_satisfied,
                   audit.beam_repair_rules_satisfied,
                   audit.exhaustive_rules_satisfied)
        self.assertEqual(best, 4)
        self.assertAlmostEqual(audit.shortcut_gain, 2 / 3)
        self.assertFalse(audit.shortcut_solves)
        beam32 = verify_drawing(
            task, beam_search_drawing(task, width=32))
        self.assertEqual(beam32.rules_satisfied, 5)

    def test_seed_400_miss_is_outside_the_named_class(self):
        # beam-32 is NOT a landed baseline, and no in-class
        # beam beats the audit on this task: the miss is
        # outside the class by construction, and widening
        # again (beam-64) still does not close it.
        self.assertNotIn("beam32", BASELINE_NAMES)
        self.assertNotIn("beam64", BASELINE_NAMES)
        task = generate_task(seed=400, width=5, height=5,
                             unique_loop=False)
        audit = audit_task(task)
        best = max(audit.greedy_rules_satisfied,
                   audit.template_rules_satisfied,
                   audit.local_search_rules_satisfied,
                   audit.lookahead_rules_satisfied,
                   audit.beam8_rules_satisfied,
                   audit.beam16_rules_satisfied,
                   audit.beam20_rules_satisfied,
                   audit.beam_repair_rules_satisfied,
                   audit.exhaustive_rules_satisfied)
        beam16 = verify_drawing(
            task, beam_search_drawing(task, width=16))
        beam20 = verify_drawing(
            task, beam_search_drawing(task, width=20))
        self.assertLessEqual(beam16.rules_satisfied, best)
        self.assertLessEqual(beam20.rules_satisfied, best)
        beam64 = verify_drawing(
            task, beam_search_drawing(task, width=64))
        self.assertEqual(beam64.rules_satisfied, 5)


if __name__ == "__main__":
    unittest.main()
