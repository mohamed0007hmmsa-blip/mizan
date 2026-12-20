"""Non-spatial planning tasks with EXACT verifiable answers (no LLM judge).

Project 2 port of the old project's ``engine/planning.py``
(``~/workspace/symbol-intelligence/engine/planning.py``), adapted to
Project 2 conventions: standalone module (no imports from the old
engine), task records serialisable to dict for the run files, and
the same deterministic scoring. Every ported function was confirmed
with a unit check in ``tests/test_planning.py`` (reference = 100,
one illegal move = 0, longer legal plan = 100*optimal/actual,
Spearman with ties, maze/blocksworld round-trip).

Two families, both randomly generated from a seed (fresh tasks every
run, like the drawing engine), with difficulty bands matching drawing
sizes:

* TEXT MAZE: a grid maze given as text (walls '#', passages ' ',
  start 'S', goal 'G'). The model must output the SHORTEST path as a
  sequence of moves U/D/L/R. The answer is verifiably correct iff it
  reaches the goal without crossing walls, and optimal iff its length
  equals the BFS shortest length. No vision, no drawing -- the maze is
  read as text and the path is a symbolic plan.
* BLOCKSWORLD-lite: a starting stack configuration and a goal
  configuration given in text (blocks A..E on the table or stacked).
  The model must output a sequence of moves ("move X onto Y" /
  "move X to table"). Verifiably correct iff every move is legal
  (only the top block of a stack moves; the destination is a clear
  block or the table) and the final configuration equals the goal.

Scoring (score_planning, 0-100, deterministic):
  optimal plan            -> 100
  legal plan reaching the goal, longer than optimal
                          -> 100 * optimal_length / actual_length
  illegal move / never reaches the goal -> 0

Difficulty bands (matching drawing sizes 5/9/13):
  small  -> maze 5x5
  medium -> maze 9x9
  large  -> blocksworld with 5 blocks (a 13x13 maze path would be a
            very long output; a 5-block plan is ~6-10 moves and is
            the harder planning test because every move must be legal
            in sequence, not just geometrically short).

Fairness rules (same as the drawing engine): the prompt forbids
internet/tools/search; the client sends no tools; no thinking limits.
"""
from __future__ import annotations

import random
import re
from collections import deque
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

NO_INTERNET_RULE = ("Do NOT use the internet, tools, or search. "
                    "Answer from your own reasoning only.")

MOVES = {"U": (-1, 0), "D": (1, 0), "L": (0, -1), "R": (0, 1)}


# ---------------------------------------------------------------------------
# Text maze
# ---------------------------------------------------------------------------

def _carve_maze(n: int, rng: random.Random) -> List[List[str]]:
    """Recursive-backtracker maze on n x n cells, rendered as a
    (2n+1) x (2n+1) char grid: '#' walls, ' ' passages."""
    h = w = 2 * n + 1
    grid = [["#"] * w for _ in range(h)]
    visited = [[False] * n for _ in range(n)]
    stack = [(0, 0)]
    visited[0][0] = True
    grid[1][1] = " "
    while stack:
        cy, cx = stack[-1]
        neighbours = []
        for dy, dx in ((-1, 0), (1, 0), (0, -1), (0, 1)):
            ny, nx = cy + dy, cx + dx
            if 0 <= ny < n and 0 <= nx < n and not visited[ny][nx]:
                neighbours.append((ny, nx, dy, dx))
        if not neighbours:
            stack.pop()
            continue
        ny, nx, dy, dx = rng.choice(neighbours)
        visited[ny][nx] = True
        grid[2 * cy + 1 + dy][2 * cx + 1 + dx] = " "
        grid[2 * ny + 1][2 * nx + 1] = " "
        stack.append((ny, nx))
    grid[1][1] = "S"
    grid[2 * n - 1][2 * n - 1] = "G"
    return grid


def _bfs_shortest(grid: List[List[str]], start, goal) -> Optional[List[str]]:
    """BFS shortest path on the char grid; returns move letters."""
    h, w = len(grid), len(grid[0])
    prev: Dict[Tuple[int, int], Tuple[Tuple[int, int], str]] = {}
    q: deque = deque([start])
    prev[start] = None  # type: ignore
    while q:
        y, x = q.popleft()
        if (y, x) == goal:
            break
        for m, (dy, dx) in MOVES.items():
            ny, nx = y + dy, x + dx
            if 0 <= ny < h and 0 <= nx < w and (ny, nx) not in prev \
                    and grid[ny][nx] != "#":
                prev[(ny, nx)] = ((y, x), m)
                q.append((ny, nx))
    if goal not in prev:
        return None
    path: List[str] = []
    cur = goal
    while cur != start:
        cur, m = prev[cur]  # type: ignore
        path.append(m)
    path.reverse()
    return path


def _parse_maze_moves(answer: str) -> List[str]:
    """Extract a move sequence. Preferred: lines consisting only of
    move letters (after stripping spaces/commas), in order. Fallback:
    all U/D/L/R letters in the whole text."""
    moves: List[str] = []
    for line in answer.splitlines():
        stripped = re.sub(r"[\s,;]+", "", line).upper()
        if stripped and re.fullmatch(r"[UDLR]+", stripped):
            moves.extend(list(stripped))
    if moves:
        return moves
    return re.findall(r"[UDLR]", answer.upper())


def _simulate_maze(grid, start, goal, moves: List[str]):
    """Returns (reached: bool, steps_used: int, illegal: bool)."""
    h, w = len(grid), len(grid[0])
    y, x = start
    for i, m in enumerate(moves):
        if m not in MOVES:
            return False, i, True
        dy, dx = MOVES[m]
        ny, nx = y + dy, x + dx
        if not (0 <= ny < h and 0 <= nx < w) or grid[ny][nx] == "#":
            return False, i, True
        y, x = ny, nx
    # Whole sequence counts: goal must hold at END.
    return (y, x) == goal, len(moves), False


def _maze_prompt(grid, n: int) -> str:
    rows = "\n".join("".join(r) for r in grid)
    return (
        f"Solve this maze. The grid is {2 * n + 1} rows x {2 * n + 1} columns. "
        f"'#' is a wall you cannot cross. ' ' is a free passage. "
        f"'S' is the start, 'G' is the goal. Moves: U = up one row, "
        f"D = down one row, L = left one column, R = right one column.\n"
        f"{rows}\n"
        f"Rules:\n"
        f"- Output the SHORTEST path from S to G as a sequence of moves, "
        f"one move per line, using only the letters U, D, L, R.\n"
        f"- Output ONLY the moves, no explanation, no extra text.\n"
        f"- {NO_INTERNET_RULE}\n"
    )


# ---------------------------------------------------------------------------
# Blocksworld-lite
# ---------------------------------------------------------------------------

def _random_partition(blocks: List[str], rng: random.Random) -> List[Tuple[str, ...]]:
    """Random partition of blocks into stacks (bottom -> top)."""
    order = blocks[:]
    rng.shuffle(order)
    stacks: List[List[str]] = []
    for b in order:
        if stacks and rng.random() < 0.5:
            stacks[rng.randrange(len(stacks))].append(b)
        else:
            stacks.append([b])
    return [tuple(s) for s in stacks]


def _fmt_stacks(stacks) -> str:
    parts = []
    for i, s in enumerate(stacks):
        parts.append(f"stack {i + 1}: {' on '.join(s)} (bottom to top)"
                     if s else f"stack {i + 1}: empty")
    return "; ".join(parts)


def _state_key(stacks) -> Tuple[Tuple[str, ...], ...]:
    return tuple(tuple(s) for s in stacks if s)


def _bw_legal_moves(stacks) -> List[Tuple[str, str]]:
    """All legal moves from a state: (block, destination) where
    destination is a block name or 'table'."""
    tops = [s[-1] for s in stacks if s]
    moves = []
    for b in tops:
        moves.append((b, "table"))
        for other in tops:
            if other != b:
                moves.append((b, other))
    return moves


def _bw_apply(stacks, move) -> Optional[List[List[str]]]:
    block, dest = move
    stacks = [list(s) for s in stacks]
    src = next((i for i, s in enumerate(stacks) if s and s[-1] == block), None)
    if src is None:
        return None
    if dest == "table":
        stacks[src].pop()
        stacks.append([block])
    else:
        dst = next((i for i, s in enumerate(stacks) if s and s[-1] == dest), None)
        if dst is None or dst == src:
            return None
        stacks[src].pop()
        stacks[dst].append(block)
    return [s for s in stacks if s]


def _bw_bfs(start, goal) -> Optional[List[Tuple[str, str]]]:
    goal_key = _state_key(goal)
    start_key = _state_key(start)
    if start_key == goal_key:
        return []
    prev: Dict = {start_key: None}
    move_used: Dict = {}
    q: deque = deque([start_key])
    while q:
        key = q.popleft()
        stacks = [list(s) for s in key]
        for mv in _bw_legal_moves(stacks):
            nxt = _bw_apply(stacks, mv)
            if nxt is None:
                continue
            nk = _state_key(nxt)
            if nk not in prev:
                prev[nk] = key
                move_used[nk] = mv
                if nk == goal_key:
                    plan: List[Tuple[str, str]] = []
                    cur = nk
                    while cur != start_key:
                        plan.append(move_used[cur])
                        cur = prev[cur]
                    plan.reverse()
                    return plan
                q.append(nk)
    return None


_MOVE_RE = re.compile(
    r"move\s+([A-Za-z])\s+(?:onto|on|to)\s+(table|[A-Za-z])",
    re.IGNORECASE)


def _parse_bw_moves(answer: str) -> List[Tuple[str, str]]:
    moves = []
    for m in _MOVE_RE.finditer(answer):
        block = m.group(1).upper()
        dest = m.group(2).lower()
        dest = "table" if dest == "table" else dest.upper()
        moves.append((block, dest))
    return moves


def _fmt_bw_move(mv) -> str:
    block, dest = mv
    return f"move {block} onto {dest}" if dest != "table" \
        else f"move {block} to table"


def _bw_prompt(start, goal, blocks: List[str]) -> str:
    return (
        f"Solve this Blocksworld problem. Blocks: {', '.join(blocks)}. "
        f"A move takes the TOP block of a stack and puts it onto the "
        f"TOP block of another stack, or onto the empty table, "
        f"where it starts a new stack after the existing stacks. "
        f"You may only move a block that is on top of its stack, "
        f"and only onto a block that is on top of its stack. "
        f"Stacks are ordered as listed: the goal is reached only "
        f"when the stacks match the goal stacks in the order "
        f"listed (empty stacks do not count), so the left-to-right "
        f"order of the stacks matters, not only which blocks are "
        f"on which.\n"
        f"Start: {_fmt_stacks(start)}.\n"
        f"Goal: {_fmt_stacks(goal)}.\n"
        f"Rules:\n"
        f"- Output the SHORTEST sequence of moves that reaches the goal, "
        f"one move per line, in the form 'move X onto Y' or "
        f"'move X to table'.\n"
        f"- Output ONLY the moves, no explanation, no extra text.\n"
        f"- {NO_INTERNET_RULE}\n"
    )


# ---------------------------------------------------------------------------
# Tasks
# ---------------------------------------------------------------------------

@dataclass
class PlanningTask:
    task_id: str
    kind: str  # "maze" | "blocksworld"
    band: str  # "small" | "medium" | "large"
    size: int  # maze n, or number of blocks
    prompt: str = ""
    reference_solution: str = ""   # reference moves, one per line
    reference_moves: list = field(default_factory=list)
    optimal_length: int = 0
    expected: dict = field(default_factory=dict)
    seed: int = 0

    def to_dict(self) -> Dict:
        """Serialisable record (no prompt duplication of the grid
        beyond ``expected``; the prompt itself is stored by the
        runner alongside)."""
        return {
            "task_id": self.task_id, "kind": self.kind, "band": self.band,
            "size": self.size, "seed": self.seed,
            "optimal_length": self.optimal_length,
            "reference_solution": self.reference_solution,
            "expected": self.expected,
        }


def _make_maze_task(task_id: str, n: int, band: str, rng, seed: int) -> PlanningTask:
    grid = _carve_maze(n, rng)
    start = (1, 1)
    goal = (2 * n - 1, 2 * n - 1)
    path = _bfs_shortest(grid, start, goal)
    assert path, "maze has no path (generator bug)"
    ref = "\n".join(path)
    return PlanningTask(
        task_id=task_id, kind="maze", band=band, size=n,
        prompt=_maze_prompt(grid, n),
        reference_solution=ref, reference_moves=path,
        optimal_length=len(path), seed=seed,
        expected={"grid": ["".join(r) for r in grid], "start": list(start),
                  "goal": list(goal), "optimal_length": len(path)})


def _make_bw_task(task_id: str, n_blocks: int, band: str, rng, seed: int) -> PlanningTask:
    blocks = [chr(ord("A") + i) for i in range(n_blocks)]
    for _ in range(200):
        start = _random_partition(blocks, rng)
        goal = _random_partition(blocks, rng)
        if _state_key(start) == _state_key(goal):
            continue
        plan = _bw_bfs(start, goal)
        if plan and len(plan) >= 3:
            ref = "\n".join(_fmt_bw_move(m) for m in plan)
            return PlanningTask(
                task_id=task_id, kind="blocksworld", band=band, size=n_blocks,
                prompt=_bw_prompt(start, goal, blocks),
                reference_solution=ref, reference_moves=plan,
                optimal_length=len(plan), seed=seed,
                expected={"start": [list(s) for s in start],
                          "goal": [list(s) for s in goal],
                          "optimal_length": len(plan)})
    raise RuntimeError("could not generate a non-trivial blocksworld task")


class PlanningTaskGenerator:
    """Seedable, non-repeating planning-task generator.

    Bands match drawing sizes: small ~ 5, medium ~ 9, large ~ 13.
    Every task carries its optimal reference solution (BFS).
    """

    BANDS = {"small": ("maze", 5), "medium": ("maze", 9),
             "large": ("blocksworld", 5)}

    def __init__(self, seed: int = 0):
        self.seed = int(seed)
        self.rng = random.Random(self.seed)
        self._counter = 0
        self._seen = set()

    def next_task(self, band: str = "small") -> PlanningTask:
        kind, size = self.BANDS[band]
        for _ in range(200):
            self._counter += 1
            task_id = f"plan-{self.seed:04d}-{self._counter:03d}"
            if kind == "maze":
                t = _make_maze_task(task_id, size, band, self.rng, self.seed)
                key = (kind, size, tuple(t.expected["grid"]))
            else:
                t = _make_bw_task(task_id, size, band, self.rng, self.seed)
                key = (kind, size, repr(t.expected["start"]),
                       repr(t.expected["goal"]))
            if key not in self._seen:
                self._seen.add(key)
                return t
        raise RuntimeError("could not generate a fresh planning task")


# ---------------------------------------------------------------------------
# Scoring
# ---------------------------------------------------------------------------

def _maze_answer_form_ok(answer: str) -> bool:
    return all(c in "UDLRudlr" or c.isspace() or c in ",;"
               for c in answer)


def _bw_answer_form_ok(answer: str) -> bool:
    covered = [False] * len(answer)
    for m in _MOVE_RE.finditer(answer):
        for i in range(m.start(), m.end()):
            covered[i] = True
    return all(cov or c.isspace() or c in ",;."
               for c, cov in zip(answer, covered))


def score_planning(answer: str, task: PlanningTask) -> Dict:
    """Deterministic 0-100 score. Optimal = 100. Legal but longer
    plan reaching the goal = 100 * optimal / actual. Illegal move
    or never reaching the goal = 0. No partial credit for a
    near-miss: the plan either solves the task or it does not
    (this is pre-registered and documented in the experiment file).
    """
    # Whole answer accounted: prose/extra moves form-invalid;
    # goal must hold at END (mirrors Rust 2026-12-20 audit).
    if task.kind == "maze":
        grid = [list(r) for r in task.expected["grid"]]
        start = tuple(task.expected["start"])
        goal = tuple(task.expected["goal"])
        moves = _parse_maze_moves(answer)
        if not _maze_answer_form_ok(answer):
            return {"score": 0.0,
                    "optimal_length": task.optimal_length,
                    "actual_length": None, "reached_goal": False,
                    "illegal": True, "n_moves_parsed": len(moves)}
        reached, steps, illegal = _simulate_maze(grid, start, goal, moves)
    elif task.kind == "blocksworld":
        start = [list(s) for s in task.expected["start"]]
        goal_key = _state_key([list(s) for s in task.expected["goal"]])
        moves = _parse_bw_moves(answer)
        if not _bw_answer_form_ok(answer):
            return {"score": 0.0,
                    "optimal_length": task.optimal_length,
                    "actual_length": None, "reached_goal": False,
                    "illegal": True, "n_moves_parsed": len(moves)}
        stacks = [list(s) for s in start]
        steps, illegal = 0, False
        for i, mv in enumerate(moves):
            nxt = _bw_apply(stacks, mv)
            if nxt is None:
                illegal = True
                steps = i
                break
            stacks = nxt
            steps = i + 1
        reached = not illegal and _state_key(stacks) == goal_key
    else:
        return {"score": 0.0, "optimal_length": task.optimal_length,
                "actual_length": None, "reached_goal": False,
                "illegal": True, "n_moves_parsed": 0}
    if illegal or not reached:
        return {"score": 0.0, "optimal_length": task.optimal_length,
                "actual_length": None,
                "reached_goal": False, "illegal": illegal,
                "n_moves_parsed": len(moves)}
    actual = steps
    score = (100.0 if actual == 0 else
             100.0 * task.optimal_length / actual)
    return {"score": round(min(score, 100.0), 2),
            "optimal_length": task.optimal_length,
            "actual_length": actual, "reached_goal": True,
            "illegal": False, "n_moves_parsed": len(moves)}


def spearman(rank_a: Dict[str, float], rank_b: Dict[str, float]) -> Optional[float]:
    """Spearman rank correlation over the models present in BOTH
    dicts (values are mean scores; ranks are derived here, ties get
    average ranks). Returns None when fewer than 3 models overlap
    (no meaningful correlation)."""
    models = [m for m in rank_a if m in rank_b]
    if len(models) < 3:
        return None
    def _ranks(vals: Dict[str, float]) -> Dict[str, float]:
        ordered = sorted(models, key=lambda m: -vals[m])
        ranks: Dict[str, float] = {}
        i = 0
        while i < len(ordered):
            j = i
            while j + 1 < len(ordered) and vals[ordered[j + 1]] == vals[ordered[i]]:
                j += 1
            avg = (i + j) / 2 + 1
            for k in range(i, j + 1):
                ranks[ordered[k]] = avg
            i = j + 1
        return ranks
    ra, rb = _ranks(rank_a), _ranks(rank_b)
    n = len(models)
    d2 = sum((ra[m] - rb[m]) ** 2 for m in models)
    return round(1 - 6 * d2 / (n * (n * n - 1)), 4)
