//! Non-spatial planning tasks with EXACT verifiable answers
//! (no LLM judge). Faithful port of `engine/planning.py`.
//!
//! * TEXT MAZE: grid maze as text ('#' walls, ' ' passages,
//!   'S' start, 'G' goal); answer = shortest path as U/D/L/R
//!   moves. Correct iff it reaches the goal without crossing
//!   walls; optimal iff its length equals the BFS length.
//! * BLOCKSWORLD-lite: start/goal stack configurations in
//!   text; answer = "move X onto Y" / "move X to table" lines.
//!   Correct iff every move is legal and the final
//!   configuration equals the goal.
//!
//! Scoring ([`score_planning`], 0-100, deterministic): optimal
//! plan 100; legal longer plan `100 * optimal / actual`;
//! illegal move / never reaches the goal 0.
//!
//! Bands: small = maze 5, medium = maze 9, large =
//! blocksworld with 5 blocks. RNG call order is Python's
//! exactly (same seed = same task).

use engine_core::pyrng::PyRandom;
use std::collections::{HashMap, HashSet, VecDeque};

/// No internet rule.
pub const NO_INTERNET_RULE: &str =
    "Do NOT use the internet, tools, or search. Answer from your own reasoning only.";

/// Move letters in Python dict order (BFS explores in this
/// order, which fixes which shortest path is the reference).
pub const MOVES: [(char, (i64, i64)); 4] =
    [('U', (-1, 0)), ('D', (1, 0)), ('L', (0, -1)), ('R', (0, 1))];

fn move_delta(m: char) -> Option<(i64, i64)> {
    MOVES.iter().find(|(c, _)| *c == m).map(|(_, d)| *d)
}

/// Rectangular, non-empty grid check shared by the maze
/// helpers: corrupt (empty/ragged) grids are rejected by the
/// callers below instead of panicking on an index.
fn grid_ok(grid: &[Vec<char>]) -> bool {
    !grid.is_empty()
        && grid
            .iter()
            .all(|row| row.len() == grid[0].len() && !row.is_empty())
}

// ---------------------------------------------------------------------------
// Text maze
// ---------------------------------------------------------------------------

/// Recursive-backtracker maze on n x n cells, rendered as a
/// (2n+1) x (2n+1) char grid.
pub fn carve_maze(n: usize, rng: &mut PyRandom) -> Vec<Vec<char>> {
    assert!(n >= 1, "maze size n must be at least 1, got {n}");
    let h = 2 * n + 1;
    let w = 2 * n + 1;
    let mut grid = vec![vec!['#'; w]; h];
    let mut visited = vec![vec![false; n]; n];
    let mut stack: Vec<(usize, usize)> = vec![(0, 0)];
    visited[0][0] = true;
    grid[1][1] = ' ';
    while let Some(&(cy, cx)) = stack.last() {
        let mut neighbours: Vec<(usize, usize, i64, i64)> = Vec::new();
        for (dy, dx) in [(-1i64, 0i64), (1, 0), (0, -1), (0, 1)] {
            let ny = cy as i64 + dy;
            let nx = cx as i64 + dx;
            if ny >= 0
                && ny < n as i64
                && nx >= 0
                && nx < n as i64
                && !visited[ny as usize][nx as usize]
            {
                neighbours.push((ny as usize, nx as usize, dy, dx));
            }
        }
        if neighbours.is_empty() {
            stack.pop();
            continue;
        }
        let (ny, nx, dy, dx) = *rng.choice(&neighbours);
        visited[ny][nx] = true;
        grid[(2 * cy as i64 + 1 + dy) as usize][(2 * cx as i64 + 1 + dx) as usize] = ' ';
        grid[2 * ny + 1][2 * nx + 1] = ' ';
        stack.push((ny, nx));
    }
    grid[1][1] = 'S';
    grid[2 * n - 1][2 * n - 1] = 'G';
    grid
}

/// BFS predecessor map: cell -> (previous cell, move taken).
type PrevMap = HashMap<(usize, usize), Option<((usize, usize), char)>>;

/// BFS shortest path on the char grid; move letters.
pub fn bfs_shortest(
    grid: &[Vec<char>],
    start: (usize, usize),
    goal: (usize, usize),
) -> Option<Vec<char>> {
    if !grid_ok(grid) {
        return None;
    }
    let h = grid.len();
    let w = grid[0].len();
    if start.0 >= h || start.1 >= w || goal.0 >= h || goal.1 >= w {
        return None;
    }
    let mut prev: PrevMap = HashMap::new();
    let mut q: VecDeque<(usize, usize)> = VecDeque::new();
    q.push_back(start);
    prev.insert(start, None);
    while let Some((y, x)) = q.pop_front() {
        if (y, x) == goal {
            break;
        }
        for (m, (dy, dx)) in MOVES {
            let ny = y as i64 + dy;
            let nx = x as i64 + dx;
            if ny >= 0 && ny < h as i64 && nx >= 0 && nx < w as i64 {
                let cell = (ny as usize, nx as usize);
                if !prev.contains_key(&cell) && grid[cell.0][cell.1] != '#' {
                    prev.insert(cell, Some(((y, x), m)));
                    q.push_back(cell);
                }
            }
        }
    }
    if !prev.contains_key(&goal) {
        return None;
    }
    let mut path: Vec<char> = Vec::new();
    let mut cur = goal;
    while cur != start {
        let (parent, m) = prev[&cur].unwrap();
        cur = parent;
        path.push(m);
    }
    path.reverse();
    Some(path)
}

/// Extract a move sequence. Preferred: lines consisting only
/// of move letters (after stripping spaces/commas/semicolons),
/// in order. Fallback: all U/D/L/R letters in the whole text.
/// (Python `_parse_maze_moves`: `re.sub(r"[\s,;]+", "", line)
/// .upper()`, fullmatch `[UDLR]+`.)
pub fn parse_maze_moves(answer: &str) -> Vec<char> {
    let mut moves: Vec<char> = Vec::new();
    for line in engine_core::py_splitlines(answer) {
        let stripped: String = line
            .chars()
            .filter(|c| !(c.is_whitespace() || *c == ',' || *c == ';'))
            .collect::<String>()
            .to_uppercase();
        if !stripped.is_empty() && stripped.chars().all(|c| "UDLR".contains(c)) {
            moves.extend(stripped.chars());
        }
    }
    if !moves.is_empty() {
        return moves;
    }
    answer
        .to_uppercase()
        .chars()
        .filter(|c| "UDLR".contains(*c))
        .collect()
}

/// Returns (reached, steps_used, illegal). The whole move
/// sequence is simulated: moves after first reaching the goal
/// still count (2026-12-20 audit -- previously simulation
/// stopped at the goal, so a duplicated plan or extra moves
/// after the goal kept a perfect score). `reached` means the
/// FINAL position is the goal; an illegal move anywhere
/// (wall, off-grid, unknown letter, corrupt grid) is illegal.
pub fn simulate_maze(
    grid: &[Vec<char>],
    start: (usize, usize),
    goal: (usize, usize),
    moves: &[char],
) -> (bool, usize, bool) {
    if !grid_ok(grid) {
        return (false, 0, true);
    }
    let h = grid.len();
    let w = grid[0].len();
    if start.0 >= h || start.1 >= w || goal.0 >= h || goal.1 >= w {
        return (false, 0, true);
    }
    let (mut y, mut x) = (start.0 as i64, start.1 as i64);
    for (i, &m) in moves.iter().enumerate() {
        let Some((dy, dx)) = move_delta(m) else {
            return (false, i, true);
        };
        let ny = y + dy;
        let nx = x + dx;
        if !(ny >= 0 && ny < h as i64 && nx >= 0 && nx < w as i64)
            || grid[ny as usize][nx as usize] == '#'
        {
            return (false, i, true);
        }
        y = ny;
        x = nx;
    }
    ((y as usize, x as usize) == goal, moves.len(), false)
}

/// Prompt text for the maze task. Dimensions are read from
/// the grid actually shown, not derived from `n`, so the
/// stated size cannot disagree with the printed maze.
pub fn maze_prompt(grid: &[Vec<char>], n: usize) -> String {
    let _ = n;
    let rows: Vec<String> = grid.iter().map(|r| r.iter().collect()).collect();
    let (d_rows, d_cols) = (grid.len(), grid.first().map(|r| r.len()).unwrap_or(0));
    format!(
        "Solve this maze. The grid is {d_rows} rows x {d_cols} columns. \
         '#' is a wall you cannot cross. ' ' is a free passage. \
         'S' is the start, 'G' is the goal. Moves: U = up one row, \
         D = down one row, L = left one column, R = right one column.\n\
         {rows}\n\
         Rules:\n\
         - Output the SHORTEST path from S to G as a sequence of moves, \
         one move per line, using only the letters U, D, L, R.\n\
         - Output ONLY the moves, no explanation, no extra text.\n\
         - {NO_INTERNET_RULE}\n",
        rows = rows.join("\n")
    )
}

// ---------------------------------------------------------------------------
// Blocksworld-lite
// ---------------------------------------------------------------------------

/// Stacks type.
pub type Stacks = Vec<Vec<String>>;

/// Random partition of blocks into stacks (bottom -> top).
pub fn random_partition(blocks: &[String], rng: &mut PyRandom) -> Stacks {
    let mut order: Vec<String> = blocks.to_vec();
    rng.shuffle(&mut order);
    let mut stacks: Stacks = Vec::new();
    for b in order {
        if !stacks.is_empty() && rng.random() < 0.5 {
            let idx = rng.randrange(stacks.len() as i64) as usize;
            stacks[idx].push(b);
        } else {
            stacks.push(vec![b]);
        }
    }
    stacks
}

/// Format the stacks as text.
pub fn fmt_stacks(stacks: &[Vec<String>]) -> String {
    let parts: Vec<String> = stacks
        .iter()
        .enumerate()
        .map(|(i, s)| {
            if s.is_empty() {
                format!("stack {}: empty", i + 1)
            } else {
                format!("stack {}: {} (bottom to top)", i + 1, s.join(" on "))
            }
        })
        .collect();
    parts.join("; ")
}

/// State key: non-empty stacks only, order preserved.
pub fn state_key(stacks: &[Vec<String>]) -> Vec<Vec<String>> {
    stacks.iter().filter(|s| !s.is_empty()).cloned().collect()
}

/// All legal moves: (block, destination) where destination is
/// a block name or "table", in Python's order.
pub fn bw_legal_moves(stacks: &[Vec<String>]) -> Vec<(String, String)> {
    let tops: Vec<String> = stacks
        .iter()
        .filter(|s| !s.is_empty())
        .map(|s| s[s.len() - 1].clone())
        .collect();
    let mut moves = Vec::new();
    for b in &tops {
        moves.push((b.clone(), "table".to_string()));
        for other in &tops {
            if other != b {
                moves.push((b.clone(), other.clone()));
            }
        }
    }
    moves
}

/// Blocksworld apply.
pub fn bw_apply(stacks: &[Vec<String>], mv: &(String, String)) -> Option<Stacks> {
    let (block, dest) = mv;
    let mut stacks: Stacks = stacks.to_vec();
    let src = stacks
        .iter()
        .position(|s| !s.is_empty() && &s[s.len() - 1] == block)?;
    if dest == "table" {
        stacks[src].pop();
        stacks.push(vec![block.clone()]);
    } else {
        let dst = stacks
            .iter()
            .position(|s| !s.is_empty() && &s[s.len() - 1] == dest)?;
        if dst == src {
            return None;
        }
        stacks[src].pop();
        stacks[dst].push(block.clone());
    }
    Some(stacks.into_iter().filter(|s| !s.is_empty()).collect())
}

/// Blocksworld bfs.
pub fn bw_bfs(start: &[Vec<String>], goal: &[Vec<String>]) -> Option<Vec<(String, String)>> {
    let goal_key = state_key(goal);
    let start_key = state_key(start);
    if start_key == goal_key {
        return Some(Vec::new());
    }
    let mut prev: HashMap<Vec<Vec<String>>, Option<Vec<Vec<String>>>> = HashMap::new();
    let mut move_used: HashMap<Vec<Vec<String>>, (String, String)> = HashMap::new();
    let mut q: VecDeque<Vec<Vec<String>>> = VecDeque::new();
    prev.insert(start_key.clone(), None);
    q.push_back(start_key.clone());
    while let Some(key) = q.pop_front() {
        let stacks: Stacks = key.clone();
        for mv in bw_legal_moves(&stacks) {
            let nxt = match bw_apply(&stacks, &mv) {
                Some(n) => n,
                None => continue,
            };
            let nk = state_key(&nxt);
            if !prev.contains_key(&nk) {
                prev.insert(nk.clone(), Some(key.clone()));
                move_used.insert(nk.clone(), mv);
                if nk == goal_key {
                    let mut plan: Vec<(String, String)> = Vec::new();
                    let mut cur = nk;
                    while cur != start_key {
                        plan.push(move_used[&cur].clone());
                        cur = prev[&cur].clone().unwrap();
                    }
                    plan.reverse();
                    return Some(plan);
                }
                q.push_back(nk);
            }
        }
    }
    None
}

/// Parse "move X onto/on/to Y|table" lines (Python `_MOVE_RE`,
/// case-insensitive). Hand-rolled equivalent of
/// `move\s+([A-Za-z])\s+(?:onto|on|to)\s+(table|[A-Za-z])`:
/// the regex engine scans left to right, and at each position
/// tries the alternatives in order (`onto` before `on`).
pub fn parse_bw_moves(answer: &str) -> Vec<(String, String)> {
    parse_bw_move_spans(answer)
        .into_iter()
        .map(|(block, dest, _, _)| (block, dest))
        .collect()
}

/// As [`parse_bw_moves`], with each match's char span, so the
/// scorer can check that nothing outside the moves (prose,
/// unknown symbols, suffixes like `tablex`) escapes counting.
fn parse_bw_move_spans(answer: &str) -> Vec<(String, String, usize, usize)> {
    let chars: Vec<char> = answer.chars().collect();
    let lower: Vec<char> = answer.to_lowercase().chars().collect();
    // Note: to_lowercase can change char count for exotic
    // input; planning answers are ASCII, and Python's
    // IGNORECASE on ASCII is the same. Fall back to the
    // original chars if lengths differ.
    let hay: &[char] = if lower.len() == chars.len() {
        &lower
    } else {
        &chars
    };
    let is_ws = |c: char| c.is_whitespace();
    let mut moves = Vec::new();
    let mut i = 0usize;
    while i < chars.len() {
        match match_bw_move(&chars, hay, i, is_ws) {
            Some((block, dest, end)) => {
                moves.push((block, dest, i, end));
                i = end;
            }
            None => i += 1,
        }
    }
    moves
}

/// Answer-form check for scoring (2026-12-20 audit): the prompt
/// says output ONLY the moves. Case and `,`/`;`/whitespace
/// separators stay accepted form variants, but any other
/// content -- prose, unknown symbols, a duplicated section's
/// heading -- makes the answer form-invalid instead of being
/// silently dropped by move extraction.
fn maze_answer_form_ok(answer: &str) -> bool {
    answer
        .chars()
        .all(|c| "UDLRudlr".contains(c) || c.is_whitespace() || c == ',' || c == ';')
}

/// Blocksworld counterpart: everything outside the matched
/// move spans must be separators only.
fn bw_answer_form_ok(answer: &str) -> bool {
    let chars: Vec<char> = answer.chars().collect();
    let mut covered = vec![false; chars.len()];
    for (_, _, start, end) in parse_bw_move_spans(answer) {
        for slot in covered.iter_mut().take(end).skip(start) {
            *slot = true;
        }
    }
    chars
        .iter()
        .zip(&covered)
        .all(|(c, cov)| *cov || c.is_whitespace() || *c == ',' || *c == ';' || *c == '.')
}

fn match_bw_move(
    chars: &[char],
    hay: &[char],
    start: usize,
    is_ws: impl Fn(char) -> bool,
) -> Option<(String, String, usize)> {
    let word = |pos: usize, w: &str| -> bool {
        let wc: Vec<char> = w.chars().collect();
        pos + wc.len() <= hay.len() && hay[pos..pos + wc.len()] == wc[..]
    };
    if !word(start, "move") {
        return None;
    }
    let mut pos = start + 4;
    if pos >= chars.len() || !is_ws(chars[pos]) {
        return None;
    }
    while pos < chars.len() && is_ws(chars[pos]) {
        pos += 1;
    }
    if pos >= chars.len() || !chars[pos].is_ascii_alphabetic() {
        return None;
    }
    let block = chars[pos].to_ascii_uppercase().to_string();
    pos += 1;
    if pos >= chars.len() || !is_ws(chars[pos]) {
        return None;
    }
    while pos < chars.len() && is_ws(chars[pos]) {
        pos += 1;
    }
    // (?:onto|on|to) in regex alternation order.
    let mut matched = false;
    for alt in ["onto", "on", "to"] {
        if word(pos, alt) {
            pos += alt.len();
            matched = true;
            break;
        }
    }
    if !matched {
        return None;
    }
    if pos >= chars.len() || !is_ws(chars[pos]) {
        return None;
    }
    while pos < chars.len() && is_ws(chars[pos]) {
        pos += 1;
    }
    if word(pos, "table") {
        return Some((block, "table".to_string(), pos + 5));
    }
    if pos < chars.len() && chars[pos].is_ascii_alphabetic() {
        let dest = chars[pos].to_ascii_uppercase().to_string();
        return Some((block, dest, pos + 1));
    }
    None
}

/// Format the blocksworld move as text.
pub fn fmt_bw_move(mv: &(String, String)) -> String {
    if mv.1 != "table" {
        format!("move {} onto {}", mv.0, mv.1)
    } else {
        format!("move {} to table", mv.0)
    }
}

/// Prompt text for the blocksworld task.
pub fn bw_prompt(start: &[Vec<String>], goal: &[Vec<String>], blocks: &[String]) -> String {
    format!(
        "Solve this Blocksworld problem. Blocks: {}. \
         A move takes the TOP block of a stack and puts it onto the \
         TOP block of another stack, or onto the empty table, \
         where it starts a new stack after the existing stacks. \
         You may only move a block that is on top of its stack, \
         and only onto a block that is on top of its stack. \
         Stacks are ordered as listed: the goal is reached only \
         when the stacks match the goal stacks in the order \
         listed (empty stacks do not count), so the left-to-right \
         order of the stacks matters, not only which blocks are \
         on which.\n\
         Start: {}.\n\
         Goal: {}.\n\
         Rules:\n\
         - Output the SHORTEST sequence of moves that reaches the goal, \
         one move per line, in the form 'move X onto Y' or \
         'move X to table'.\n\
         - Output ONLY the moves, no explanation, no extra text.\n\
         - {NO_INTERNET_RULE}\n",
        blocks.join(", "),
        fmt_stacks(start),
        fmt_stacks(goal)
    )
}

// ---------------------------------------------------------------------------
// Tasks
// ---------------------------------------------------------------------------

/// The `expected` record: maze grid/start/goal or blocksworld
/// start/goal, plus optimal length (Python dict).
#[derive(Clone, Debug, PartialEq)]
pub enum Expected {
    /// Maze variant.
    Maze {
        /// Grid.
        grid: Vec<String>,
        /// Start position.
        start: (usize, usize),
        /// Goal position.
        goal: (usize, usize),
        /// Optimal length.
        optimal_length: usize,
    },
    /// Blocksworld variant.
    Blocksworld {
        /// Start position.
        start: Stacks,
        /// Goal position.
        goal: Stacks,
        /// Optimal length.
        optimal_length: usize,
    },
}

impl Expected {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        match self {
            Expected::Maze {
                grid,
                start,
                goal,
                optimal_length,
            } => {
                let rows: Vec<String> = grid.iter().map(|r| engine_core::json_str(r)).collect();
                format!(
                    "{{\"grid\": [{}], \"start\": [{}, {}], \
                     \"goal\": [{}, {}], \"optimal_length\": {}}}",
                    rows.join(", "),
                    start.0,
                    start.1,
                    goal.0,
                    goal.1,
                    optimal_length
                )
            }
            Expected::Blocksworld {
                start,
                goal,
                optimal_length,
            } => {
                let fmt = |stacks: &Stacks| -> String {
                    let ss: Vec<String> = stacks
                        .iter()
                        .map(|s| {
                            let bs: Vec<String> =
                                s.iter().map(|b| engine_core::json_str(b)).collect();
                            format!("[{}]", bs.join(", "))
                        })
                        .collect();
                    format!("[{}]", ss.join(", "))
                };
                format!(
                    "{{\"start\": {}, \"goal\": {}, \"optimal_length\": {}}}",
                    fmt(start),
                    fmt(goal),
                    optimal_length
                )
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
/// Planning task record (see the module documentation).
pub struct PlanningTask {
    /// Task id.
    pub task_id: String,
    /// Kind tag.
    pub kind: String, // "maze" | "blocksworld"
    /// Difficulty band.
    pub band: String, // "small" | "medium" | "large"
    /// Size.
    pub size: usize, // maze n, or number of blocks
    /// Prompt text sent to the model (never states the answer).
    pub prompt: String,
    /// Reference solution.
    pub reference_solution: String,
    /// Reference moves: maze letters as 1-char strings, or
    /// blocksworld moves formatted ("move X onto Y") -- Python
    /// keeps maze moves as letters and bw moves as tuples;
    /// `reference_solution` is the canonical text either way.
    pub reference_moves: Vec<String>,
    /// Optimal length.
    pub optimal_length: usize,
    /// Expected value.
    pub expected: Expected,
    /// Seed for the deterministic generator (same seed, same task).
    pub seed: i64,
}

impl PlanningTask {
    /// Python `to_dict()` as JSON (same keys, same order).
    pub fn to_json(&self) -> String {
        format!(
            "{{\"task_id\": {}, \"kind\": {}, \"band\": {}, \
             \"size\": {}, \"seed\": {}, \"optimal_length\": {}, \
             \"reference_solution\": {}, \"expected\": {}}}",
            engine_core::json_str(&self.task_id),
            engine_core::json_str(&self.kind),
            engine_core::json_str(&self.band),
            self.size,
            self.seed,
            self.optimal_length,
            engine_core::json_str(&self.reference_solution),
            self.expected.to_json()
        )
    }
}

/// Make a maze task.
pub fn make_maze_task(
    task_id: &str,
    n: usize,
    band: &str,
    rng: &mut PyRandom,
    seed: i64,
) -> PlanningTask {
    // n == 1 puts start and goal on the same cell: the
    // reference solution would be empty and score 0 against
    // itself (2026-12-20 audit). The generator bands use 5/9.
    assert!(n >= 2, "maze task size n must be at least 2, got {n}");
    let grid = carve_maze(n, rng);
    let start = (1, 1);
    let goal = (2 * n - 1, 2 * n - 1);
    let path = bfs_shortest(&grid, start, goal).expect("maze has no path (generator bug)");
    let reference_moves: Vec<String> = path.iter().map(|c| c.to_string()).collect();
    PlanningTask {
        task_id: task_id.to_string(),
        kind: "maze".to_string(),
        band: band.to_string(),
        size: n,
        prompt: maze_prompt(&grid, n),
        reference_solution: reference_moves.join("\n"),
        optimal_length: path.len(),
        reference_moves,
        seed,
        expected: Expected::Maze {
            grid: grid.iter().map(|r| r.iter().collect()).collect(),
            start,
            goal,
            optimal_length: path.len(),
        },
    }
}

/// Make a blocksworld task.
pub fn make_bw_task(
    task_id: &str,
    n_blocks: usize,
    band: &str,
    rng: &mut PyRandom,
    seed: i64,
) -> Result<PlanningTask, String> {
    // Block names are single letters A-Z; beyond 26 the naming
    // arithmetic produced punctuation/duplicate names.
    if n_blocks > 26 {
        return Err(format!(
            "blocksworld supports at most 26 blocks (A-Z), got {n_blocks}"
        ));
    }
    let blocks: Vec<String> = (0..n_blocks)
        .map(|i| ((b'A' + i as u8) as char).to_string())
        .collect();
    for _ in 0..200 {
        let start = random_partition(&blocks, rng);
        let goal = random_partition(&blocks, rng);
        if state_key(&start) == state_key(&goal) {
            continue;
        }
        if let Some(plan) = bw_bfs(&start, &goal) {
            if plan.len() >= 3 {
                let reference_moves: Vec<String> = plan.iter().map(fmt_bw_move).collect();
                return Ok(PlanningTask {
                    task_id: task_id.to_string(),
                    kind: "blocksworld".to_string(),
                    band: band.to_string(),
                    size: n_blocks,
                    prompt: bw_prompt(&start, &goal, &blocks),
                    reference_solution: reference_moves.join("\n"),
                    optimal_length: plan.len(),
                    reference_moves,
                    seed,
                    expected: Expected::Blocksworld {
                        start,
                        goal,
                        optimal_length: plan.len(),
                    },
                });
            }
        }
    }
    Err("could not generate a non-trivial blocksworld task".to_string())
}

/// Seedable, non-repeating planning-task generator. Bands
/// match drawing sizes: small ~ 5, medium ~ 9, large ~ 13.
pub struct PlanningTaskGenerator {
    /// Seed for the deterministic generator (same seed, same task).
    pub seed: i64,
    rng: PyRandom,
    counter: usize,
    seen: HashSet<String>,
}

impl PlanningTaskGenerator {
    /// Bands.
    pub const BANDS: [(&'static str, &'static str, usize); 3] = [
        ("small", "maze", 5),
        ("medium", "maze", 9),
        ("large", "blocksworld", 5),
    ];

    /// Construct a new value.
    pub fn new(seed: i64) -> Self {
        PlanningTaskGenerator {
            seed,
            rng: PyRandom::seed_i128(seed as i128),
            counter: 0,
            seen: HashSet::new(),
        }
    }

    /// Next task in the sequence.
    pub fn next_task(&mut self, band: &str) -> Result<PlanningTask, String> {
        let (_, kind, size) = Self::BANDS
            .iter()
            .find(|(b, _, _)| *b == band)
            .copied()
            .ok_or_else(|| format!("KeyError: {}", engine_core::py_repr_str(band)))?;
        for _ in 0..200 {
            self.counter += 1;
            let task_id = format!("plan-{:04}-{:03}", self.seed, self.counter);
            let (task, key) = if kind == "maze" {
                let t = make_maze_task(&task_id, size, band, &mut self.rng, self.seed);
                let key = match &t.expected {
                    Expected::Maze { grid, .. } => {
                        format!("maze|{size}|{}", grid.join("\n"))
                    }
                    _ => unreachable!(),
                };
                (t, key)
            } else {
                let t = make_bw_task(&task_id, size, band, &mut self.rng, self.seed)?;
                let key = match &t.expected {
                    Expected::Blocksworld { start, goal, .. } => {
                        format!("blocksworld|{size}|{start:?}|{goal:?}")
                    }
                    _ => unreachable!(),
                };
                (t, key)
            };
            if !self.seen.contains(&key) {
                self.seen.insert(key);
                return Ok(task);
            }
        }
        Err("could not generate a fresh planning task".to_string())
    }
}

// ---------------------------------------------------------------------------
// Scoring
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
/// Planning score record (see the module documentation).
pub struct PlanningScore {
    /// Score.
    pub score: f64,
    /// Optimal length.
    pub optimal_length: usize,
    /// Actual length.
    pub actual_length: Option<usize>,
    /// Whether the goal was reached.
    pub reached_goal: bool,
    /// Illegal moves.
    pub illegal: bool,
    /// Moves parsed.
    pub n_moves_parsed: usize,
}

impl PlanningScore {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        format!(
            "{{\"score\": {}, \"optimal_length\": {}, \
             \"actual_length\": {}, \"reached_goal\": {}, \
             \"illegal\": {}, \"n_moves_parsed\": {}}}",
            if self.score.is_finite() {
                format!("{}", self.score)
            } else {
                "null".to_string()
            },
            self.optimal_length,
            match self.actual_length {
                Some(n) => n.to_string(),
                None => "null".to_string(),
            },
            self.reached_goal,
            self.illegal,
            self.n_moves_parsed
        )
    }
}

/// Python `round(x, 2)`: round-half-even on the exact binary
/// value. Rust's `{:.2}` formatting also rounds the exact
/// binary value half-even; parse it back.
pub(crate) fn py_round(x: f64, digits: usize) -> f64 {
    format!("{x:.digits$}").parse::<f64>().unwrap_or(x)
}

/// Deterministic 0-100 score. Optimal = 100. Legal but longer
/// = `100 * optimal / actual`. Illegal / never reaches = 0.
///
/// The WHOLE answer is accounted (2026-12-20 audit): content
/// outside the moves (prose, unknown symbols) is form-invalid
/// and scores 0, and moves after first reaching the goal still
/// count -- the goal must hold at the END of the sequence, so
/// a duplicated plan or extra trailing moves cannot keep 100.
/// A corrupt task record (kind/expected mismatch, unknown
/// kind) scores 0 instead of panicking.
pub fn score_planning(answer: &str, task: &PlanningTask) -> PlanningScore {
    let zero = |illegal: bool, n_moves: usize| PlanningScore {
        score: 0.0,
        optimal_length: task.optimal_length,
        actual_length: None,
        reached_goal: false,
        illegal,
        n_moves_parsed: n_moves,
    };
    let (reached, steps, illegal, n_moves) = match (task.kind.as_str(), &task.expected) {
        (
            "maze",
            Expected::Maze {
                grid, start, goal, ..
            },
        ) => {
            let moves = parse_maze_moves(answer);
            if !maze_answer_form_ok(answer) {
                return zero(true, moves.len());
            }
            let grid_chars: Vec<Vec<char>> = grid.iter().map(|r| r.chars().collect()).collect();
            let (reached, steps, illegal) = simulate_maze(&grid_chars, *start, *goal, &moves);
            (reached, steps, illegal, moves.len())
        }
        ("blocksworld", Expected::Blocksworld { start, goal, .. }) => {
            let moves = parse_bw_moves(answer);
            if !bw_answer_form_ok(answer) {
                return zero(true, moves.len());
            }
            let goal_key = state_key(goal);
            let mut stacks: Stacks = start.clone();
            let (mut steps, mut illegal) = (0usize, false);
            for (i, mv) in moves.iter().enumerate() {
                match bw_apply(&stacks, mv) {
                    None => {
                        illegal = true;
                        steps = i;
                        break;
                    }
                    Some(nxt) => {
                        stacks = nxt;
                        steps = i + 1;
                    }
                }
            }
            let reached = !illegal && state_key(&stacks) == goal_key;
            (reached, steps, illegal, moves.len())
        }
        _ => return zero(true, 0),
    };
    if illegal || !reached {
        return PlanningScore {
            score: 0.0,
            optimal_length: task.optimal_length,
            actual_length: None,
            reached_goal: false,
            illegal,
            n_moves_parsed: n_moves,
        };
    }
    let actual = steps;
    // Degenerate already-at-goal record: empty plan is optimal.
    let score = if actual == 0 {
        100.0
    } else {
        100.0 * task.optimal_length as f64 / actual as f64
    };
    PlanningScore {
        score: py_round(score.min(100.0), 2),
        optimal_length: task.optimal_length,
        actual_length: Some(actual),
        reached_goal: true,
        illegal: false,
        n_moves_parsed: n_moves,
    }
}

/// Spearman rank correlation over the models present in BOTH
/// dicts (values are mean scores; ties get average ranks).
/// `None` when fewer than 3 models overlap. Input order is
/// Python dict insertion order (it fixes tie order in the
/// stable sort, though average ranks make the result
/// order-independent).
pub fn spearman(rank_a: &[(String, f64)], rank_b: &[(String, f64)]) -> Option<f64> {
    let get = |dict: &[(String, f64)], m: &str| -> Option<f64> {
        dict.iter().find(|(k, _)| k == m).map(|(_, v)| *v)
    };
    // Corrupt inputs (non-finite scores, a model listed twice)
    // have no defined correlation; previously NaN produced a
    // nonsense number and duplicates were double-counted.
    let corrupt = |dict: &[(String, f64)]| {
        dict.iter().any(|(_, v)| !v.is_finite())
            || dict
                .iter()
                .enumerate()
                .any(|(i, (m, _))| dict[..i].iter().any(|(o, _)| o == m))
    };
    if corrupt(rank_a) || corrupt(rank_b) {
        return None;
    }
    let models: Vec<String> = rank_a
        .iter()
        .map(|(m, _)| m.clone())
        .filter(|m| get(rank_b, m).is_some())
        .collect();
    if models.len() < 3 {
        return None;
    }
    let ranks = |vals: &[(String, f64)]| -> HashMap<String, f64> {
        let mut ordered: Vec<String> = models.clone();
        // Python sorted(..., key=lambda m: -vals[m]) is stable.
        ordered.sort_by(|a, b| {
            let va = -get(vals, a).unwrap();
            let vb = -get(vals, b).unwrap();
            va.partial_cmp(&vb).unwrap_or(std::cmp::Ordering::Equal)
        });
        let mut ranks: HashMap<String, f64> = HashMap::new();
        let mut i = 0usize;
        while i < ordered.len() {
            let mut j = i;
            while j + 1 < ordered.len() && get(vals, &ordered[j + 1]) == get(vals, &ordered[i]) {
                j += 1;
            }
            let avg = (i + j) as f64 / 2.0 + 1.0;
            for name in &ordered[i..=j] {
                ranks.insert(name.clone(), avg);
            }
            i = j + 1;
        }
        ranks
    };
    let ra = ranks(rank_a);
    let rb = ranks(rank_b);
    let n = models.len() as f64;
    let d2: f64 = models.iter().map(|m| (ra[m] - rb[m]).powi(2)).sum();
    Some(py_round(1.0 - 6.0 * d2 / (n * (n * n - 1.0)), 4))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn maze_reference_scores_100() {
        let mut gen = PlanningTaskGenerator::new(7);
        for band in ["small", "medium"] {
            let task = gen.next_task(band).unwrap();
            let score = score_planning(&task.reference_solution, &task);
            assert_eq!(score.score, 100.0, "{band}");
            assert!(score.reached_goal && !score.illegal);
            // One illegal move (into the border wall) scores 0:
            // from (1,1) moving U hits '#'.
            let bad = format!("U\n{}", task.reference_solution);
            let score = score_planning(&bad, &task);
            assert_eq!(score.score, 0.0);
            assert!(score.illegal);
            // Empty answer never reaches.
            let score = score_planning("", &task);
            assert_eq!(score.score, 0.0);
            assert!(!score.reached_goal);
        }
    }

    #[test]
    fn blocksworld_reference_scores_100() {
        let mut gen = PlanningTaskGenerator::new(11);
        let task = gen.next_task("large").unwrap();
        assert_eq!(task.kind, "blocksworld");
        assert!(task.optimal_length >= 3);
        let score = score_planning(&task.reference_solution, &task);
        assert_eq!(score.score, 100.0);
        // Illegal: move a buried block / nonsense.
        let score = score_planning("move A onto A", &task);
        assert_eq!(score.score, 0.0);
    }

    #[test]
    fn deterministic_per_seed() {
        let mut a = PlanningTaskGenerator::new(3);
        let mut b = PlanningTaskGenerator::new(3);
        for band in ["small", "medium", "large", "small"] {
            assert_eq!(
                a.next_task(band).unwrap().to_json(),
                b.next_task(band).unwrap().to_json()
            );
        }
    }

    #[test]
    fn spearman_ties_and_too_few() {
        let a: Vec<(String, f64)> = [("m1", 90.0), ("m2", 80.0), ("m3", 80.0), ("m4", 10.0)]
            .iter()
            .map(|(m, v)| (m.to_string(), *v))
            .collect();
        assert_eq!(spearman(&a, &a), Some(1.0));
        let rev: Vec<(String, f64)> = a.iter().map(|(m, v)| (m.clone(), 100.0 - v)).collect();
        // Ties in both, reversed: not exactly -1 with the
        // d2 formula; Python gives -0.8 for this shape.
        assert_eq!(spearman(&a, &rev), Some(-0.8));
        assert_eq!(spearman(&a[..2], &a[..2]), None);
    }

    #[test]
    fn parse_bw_variants() {
        assert_eq!(
            parse_bw_moves("Move a ONTO b\nmove C to table; move D on E"),
            vec![
                ("A".to_string(), "B".to_string()),
                ("C".to_string(), "table".to_string()),
                ("D".to_string(), "E".to_string()),
            ]
        );
        assert_eq!(parse_maze_moves("R, R\nD D"), vec!['R', 'R', 'D', 'D']);
        // Fallback: letters inside prose.
        assert_eq!(parse_maze_moves("go Right then Down"), vec!['R', 'D']);
    }

    #[test]
    fn prompt_wording_stack_order_and_maze_dims() {
        // Stack order is part of the goal state; the prompt
        // must say so (2026-12-20 prompt audit).
        let start = vec![vec!["A".to_string()], vec!["B".to_string()]];
        let goal = vec![vec!["B".to_string()], vec!["A".to_string()]];
        let prompt = bw_prompt(&start, &goal, &["A".to_string(), "B".to_string()]);
        assert!(prompt.contains("in the order listed"), "{prompt}");
        // Maze dimensions come from the grid shown, not from n.
        let grid = vec![
            vec!['#', '#', '#', '#'],
            vec!['#', 'S', 'G', '#'],
            vec!['#', '#', '#', '#'],
        ];
        let prompt = maze_prompt(&grid, 99);
        assert!(prompt.contains("3 rows x 4 columns"), "{prompt}");
    }
    #[test]
    fn extra_unknown_duplicated_content_never_keeps_100() {
        // 2026-12-20 audit: before the fix, all four variants
        // below scored 100 on 60 of 60 sampled tasks (40 maze +
        // 20 blocksworld, seeds 0..20): move extraction dropped
        // non-move content and simulation stopped at the goal.
        let mut checked = 0;
        for seed in 0..20i64 {
            let mut gen = PlanningTaskGenerator::new(seed);
            for band in ["small", "medium", "large"] {
                let task = gen.next_task(band).unwrap();
                checked += 1;
                assert_eq!(score_planning(&task.reference_solution, &task).score, 100.0);
                // TASK/SEED bookkeeping never reaches the model.
                assert!(!task.prompt.contains(&task.task_id));
                assert!(!task.prompt.contains("TASK "));
                assert!(!task.prompt.contains("SEED "));
                let extra = if task.kind == "maze" {
                    "U"
                } else {
                    "move A to table"
                };
                for variant in [
                    format!("{}\n€€€", task.reference_solution),
                    format!("here is my plan\n{}\nthanks", task.reference_solution),
                    format!("{0}\n{0}", task.reference_solution),
                    format!("{}\n{extra}", task.reference_solution),
                ] {
                    let score = score_planning(&variant, &task);
                    assert!(
                        score.score < 100.0,
                        "{band} seed {seed}: {variant:?} -> {}",
                        score.score
                    );
                }
                // Unknown/prose content is form-invalid: exactly 0.
                assert_eq!(
                    score_planning(&format!("{}\n€€€", task.reference_solution), &task).score,
                    0.0
                );
            }
        }
        assert_eq!(checked, 60);
        // Accepted form variants stay accepted (case, separators).
        let mut gen = PlanningTaskGenerator::new(7);
        let maze = gen.next_task("small").unwrap();
        assert_eq!(
            score_planning(&maze.reference_solution.to_lowercase(), &maze).score,
            100.0
        );
        assert_eq!(
            score_planning(&maze.reference_solution.replace('\n', ", "), &maze).score,
            100.0
        );
        let mut gen = PlanningTaskGenerator::new(11);
        let bw = gen.next_task("large").unwrap();
        assert_eq!(
            score_planning(&bw.reference_solution.to_lowercase(), &bw).score,
            100.0
        );
        // Suffix/prefix junk glued to a move is not dropped.
        assert_eq!(
            score_planning(&bw.reference_solution.replacen('\n', "xyz\n", 1), &bw).score,
            0.0
        );
        assert_eq!(
            score_planning(&format!("x{}", bw.reference_solution), &bw).score,
            0.0
        );
    }

    #[test]
    fn corrupt_inputs_do_not_panic() {
        // Empty/ragged grids, out-of-bounds cells, unknown move
        // letters: graceful None/illegal, no index panic.
        assert_eq!(bfs_shortest(&[], (0, 0), (0, 0)), None);
        assert_eq!(
            bfs_shortest(&[vec!['S', ' '], vec![' ']], (0, 0), (0, 1)),
            None
        );
        assert_eq!(bfs_shortest(&[vec!['S', 'G']], (5, 5), (0, 1)), None);
        assert_eq!(simulate_maze(&[], (0, 0), (0, 0), &['R']), (false, 0, true));
        assert_eq!(
            simulate_maze(&[vec!['S', 'G']], (0, 0), (0, 1), &['X']),
            (false, 0, true)
        );
        assert_eq!(
            simulate_maze(&[vec!['S', ' '], vec![' ']], (0, 0), (0, 1), &['D', 'R']),
            (false, 0, true)
        );
        // Moves after the goal count; goal must hold at the end.
        assert_eq!(
            simulate_maze(
                &[vec!['S', ' ', 'G']],
                (0, 0),
                (0, 2),
                &['R', 'R', 'L', 'R']
            ),
            (true, 4, false)
        );
        // Kind/expected mismatch and unknown kind score 0.
        let mut gen = PlanningTaskGenerator::new(11);
        let mut task = gen.next_task("large").unwrap();
        task.kind = "maze".to_string();
        assert_eq!(score_planning(&task.reference_solution, &task).score, 0.0);
        task.kind = "bogus".to_string();
        assert_eq!(score_planning(&task.reference_solution, &task).score, 0.0);
        // Block names are A-Z only.
        assert!(make_bw_task(
            "x",
            27,
            "large",
            &mut engine_core::pyrng::PyRandom::seed_i128(5),
            5
        )
        .is_err());
        // Spearman: NaN / duplicate models are undefined.
        let nan: Vec<(String, f64)> =
            vec![("a".into(), f64::NAN), ("b".into(), 1.0), ("c".into(), 2.0)];
        let ok: Vec<(String, f64)> = vec![("a".into(), 1.0), ("b".into(), 2.0), ("c".into(), 3.0)];
        assert_eq!(spearman(&nan, &ok), None);
        let dup: Vec<(String, f64)> = vec![("a".into(), 1.0), ("a".into(), 1.0), ("b".into(), 2.0)];
        assert_eq!(spearman(&dup, &ok), None);
    }

    #[test]
    #[should_panic(expected = "at least 2")]
    fn maze_task_size_one_rejected_loudly() {
        // n == 1: start == goal, empty reference scored 0
        // against itself before the audit.
        let _ = make_maze_task(
            "t1",
            1,
            "small",
            &mut engine_core::pyrng::PyRandom::seed_i128(3),
            3,
        );
    }

    #[test]
    fn prompt_ideal_fingerprint_unchanged_by_scoring_fix() {
        // FNV-1a over prompt + reference + task_id for seeds
        // 0..20 x 3 bands, recorded before the 2026-12-20
        // scoring fix: prompts, ideals and seeds are unchanged;
        // only scoring tightened.
        fn fnv(s: &str, h: &mut u64) {
            for b in s.bytes() {
                *h ^= b as u64;
                *h = h.wrapping_mul(0x100000001b3);
            }
            *h ^= 0xff;
            *h = h.wrapping_mul(0x100000001b3);
        }
        let mut h: u64 = 0xcbf29ce484222325;
        for seed in 0..20i64 {
            let mut gen = PlanningTaskGenerator::new(seed);
            for band in ["small", "medium", "large"] {
                let task = gen.next_task(band).unwrap();
                fnv(&task.prompt, &mut h);
                fnv(&task.reference_solution, &mut h);
                fnv(&task.task_id, &mut h);
            }
        }
        assert_eq!(h, 0xedb7272518c20ab5);
    }

    fn fnv_20261220(s: &str) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        for b in s.bytes() {
            h ^= b as u64;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        h
    }
    fn bare_nonfinite_20261220(s: &str) -> bool {
        s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '-'))
            .any(|t| t == "NaN" || t == "inf" || t == "-inf")
    }

    #[test]
    fn valid_output_fingerprint_20261220() {
        let task = PlanningTask {
            task_id: "p1".into(),
            kind: "maze".into(),
            band: "small".into(),
            size: 5,
            prompt: "go".into(),
            reference_solution: "RR".into(),
            reference_moves: vec!["R".into()],
            optimal_length: 2,
            expected: Expected::Maze {
                grid: vec!["..".into()],
                start: (0, 0),
                goal: (1, 0),
                optimal_length: 2,
            },
            seed: 7,
        };
        let s = format!(
            "{}{}",
            task.to_json(),
            PlanningScore {
                score: 50.0,
                optimal_length: 2,
                actual_length: Some(4),
                reached_goal: true,
                illegal: false,
                n_moves_parsed: 4
            }
            .to_json()
        );
        assert_eq!(
            (s.len(), fnv_20261220(&s)),
            (320, 9400899640665534044),
            "{s}"
        );
    }
    #[test]
    fn nonfinite_json_renders_null_20261220() {
        for v in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            let s = PlanningScore {
                score: v,
                optimal_length: 2,
                actual_length: None,
                reached_goal: false,
                illegal: true,
                n_moves_parsed: 0,
            }
            .to_json();
            assert!(!bare_nonfinite_20261220(&s), "{s}");
            assert!(s.contains("\"score\": null"), "{s}");
        }
    }
}
