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

/// Largest maze size [`try_carve_maze`] accepts. The rendered
/// grid is (2n+1)^2 cells, so n = 512 is ~1.05M cells -- the
/// house grid-cell scale (`MAX_GRID_CELLS` = 1_000_000 in
/// engine-text) and ~39x the largest generator band (13).
/// Before this bound (2026-12-24 audit) only overflow of 2n+1
/// was rejected: n = 0 and n > (usize::MAX - 1) / 2 panicked on
/// asserts, and any merely-huge n (e.g. 1_000_000) passed the
/// asserts and aborted the process trying to allocate a
/// (2n+1)^2 char grid -- an uncatchable alloc failure, worse
/// than a panic. Forged/degenerate sizes are now a typed `Err`.
pub const MAX_MAZE_N: usize = 512;

/// Recursive-backtracker maze on n x n cells, rendered as a
/// (2n+1) x (2n+1) char grid. Typed path: `n` outside
/// `1..=MAX_MAZE_N` is an `Err`, never a panic or alloc abort,
/// and the RNG is not advanced on the error path. Valid sizes
/// produce byte-identical grids (and consume the RNG in the
/// same order) as the pre-bound implementation.
pub fn try_carve_maze(n: usize, rng: &mut PyRandom) -> Result<Vec<Vec<char>>, String> {
    if n == 0 || n > MAX_MAZE_N {
        return Err(format!("maze size n must be in 1..={MAX_MAZE_N}, got {n}"));
    }
    // Checked even though the bound above makes overflow
    // unreachable: the arithmetic must stay safe if the bound
    // is ever raised.
    let side = n
        .checked_mul(2)
        .and_then(|v| v.checked_add(1))
        .ok_or_else(|| format!("maze size n too large, got {n}"))?;
    let mut grid = vec![vec!['#'; side]; side];
    let mut visited = vec![vec![false; n]; n];
    let mut stack: Vec<(usize, usize)> = vec![(0, 0)];
    visited[0][0] = true;
    grid[1][1] = ' ';
    while let Some(&(cy, cx)) = stack.last() {
        // Neighbour order U, D, L, R fixes the RNG choice list,
        // hence the carved grid, exactly as before.
        let mut neighbours: Vec<(usize, usize)> = Vec::new();
        for (ny, nx) in [
            (cy.checked_sub(1), Some(cx)),
            (cy.checked_add(1), Some(cx)),
            (Some(cy), cx.checked_sub(1)),
            (Some(cy), cx.checked_add(1)),
        ] {
            if let (Some(ny), Some(nx)) = (ny, nx) {
                if ny < n && nx < n && !visited[ny][nx] {
                    neighbours.push((ny, nx));
                }
            }
        }
        if neighbours.is_empty() {
            stack.pop();
            continue;
        }
        let (ny, nx) = *rng.choice(&neighbours);
        visited[ny][nx] = true;
        // Wall cell midway between the two cell centres
        // (2cy+1, 2cx+1) and (2ny+1, 2nx+1).
        grid[cy + ny + 1][cx + nx + 1] = ' ';
        grid[2 * ny + 1][2 * nx + 1] = ' ';
        stack.push((ny, nx));
    }
    grid[1][1] = 'S';
    grid[side - 2][side - 2] = 'G';
    Ok(grid)
}

/// Loud wrapper over [`try_carve_maze`] for callers with
/// generated (in-bound) sizes; panics with the typed message
/// on a degenerate size. Callers holding a forged/external
/// size must use [`try_carve_maze`].
pub fn carve_maze(n: usize, rng: &mut PyRandom) -> Vec<Vec<char>> {
    match try_carve_maze(n, rng) {
        Ok(grid) => grid,
        Err(e) => panic!("{e}"),
    }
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
    // Fortify 2026-12-22: a wall start/goal is corrupt, not a
    // zero-length success (start == goal on '#' returned Some([]),
    // and a wall start expanded into free cells).
    if grid[start.0][start.1] == '#' || grid[goal.0][goal.1] == '#' {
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
    if grid[start.0][start.1] == '#' || grid[goal.0][goal.1] == '#' {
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

/// Fortify 2026-12-22: block names must be distinct and none may
/// be "table" (the destination keyword). With duplicates a move
/// text does not determine which block moves (first match won
/// silently); a block named "table" can never be a destination.
fn bw_state_valid(stacks: &[Vec<String>]) -> bool {
    let mut seen: HashSet<&str> = HashSet::new();
    stacks
        .iter()
        .flatten()
        .all(|b| b != "table" && seen.insert(b.as_str()))
}

/// All legal moves: (block, destination) where destination is
/// a block name or "table", in Python's order. Invalid states
/// (duplicate names / a block named "table") have no legal moves.
pub fn bw_legal_moves(stacks: &[Vec<String>]) -> Vec<(String, String)> {
    if !bw_state_valid(stacks) {
        return Vec::new();
    }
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
    if !bw_state_valid(stacks) {
        return None;
    }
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

/// Largest block count [`try_bw_bfs`] will search. A state is
/// a permutation of the blocks cut into ordered stacks, so
/// the state space is n! * 2^(n-1): 5 blocks 1_920 states,
/// 8 blocks 5_160_960, 9 blocks 92_897_280, 10 blocks
/// 1_857_945_600, 12 blocks 980_995_276_800 -- so an
/// unbounded forged state (2026-12-24 audit: 9/12 blocks, or
/// 8 blocks with 10_000-byte names cloned into every state
/// key) hangs or aborts on allocation instead of returning.
/// The bound matches the only generators/scorers: `make_bw_task`
/// generates 3..=8 blocks and `score_planning` fails closed
/// above 8. Identity/mismatch/invalid inputs of any size are
/// still answered without searching (see [`try_bw_bfs`]).
pub const MAX_BW_BLOCKS: usize = 8;

/// Hard visited-state budget for [`try_bw_bfs`]: exactly the
/// full state count for [`MAX_BW_BLOCKS`] blocks
/// (8! * 2^7). With the block bound the budget is
/// unreachable; it is defence in depth so raising the block
/// bound cannot silently reintroduce the explosion -- the
/// search returns a typed `Err` instead.
pub const MAX_BW_BFS_STATES: usize = 5_160_960;

/// Blocksworld BFS, typed path. `Ok(Some(plan))` is a shortest
/// plan, `Ok(None)` means invalid (duplicate/"table" names) or
/// mismatched block sets or genuinely unreachable, and `Err`
/// means the search itself is refused: more than
/// [`MAX_BW_BLOCKS`] blocks would have to be searched, or the
/// visited-state budget was hit. Inputs that need no search --
/// start already equals goal, mismatched sets, invalid names
/// -- keep their previous answers at any size. Valid searches
/// return byte-identical plans to the pre-bound implementation
/// (same move order: tops in stack order, "table" before other
/// tops; states are u64-encoded ids internally only, so a
/// long block name is copied once, not once per state).
pub fn try_bw_bfs(
    start: &[Vec<String>],
    goal: &[Vec<String>],
) -> Result<Option<Vec<(String, String)>>, String> {
    // Invalid states, or start/goal holding different block sets,
    // are unreachable by construction; reject before searching
    // (the search would otherwise exhaust the whole state space).
    if !bw_state_valid(start) || !bw_state_valid(goal) {
        return Ok(None);
    }
    let mut start_blocks: Vec<&String> = start.iter().flatten().collect();
    let mut goal_blocks: Vec<&String> = goal.iter().flatten().collect();
    start_blocks.sort();
    goal_blocks.sort();
    if start_blocks != goal_blocks {
        return Ok(None);
    }
    let goal_key = state_key(goal);
    let start_key = state_key(start);
    if start_key == goal_key {
        return Ok(Some(Vec::new()));
    }
    let n_blocks = start_blocks.len();
    if n_blocks > MAX_BW_BLOCKS {
        return Err(format!(
            "blocksworld BFS supports at most {MAX_BW_BLOCKS} blocks \
             (permutation-and-stacks state space), got {n_blocks}"
        ));
    }
    // Intern names to ids (start flatten order), then encode
    // each state in one u64: at most 2*8-1 = 15 symbols (block
    // ids 0..8 plus a stack separator), 4 bits each, length in
    // the top 4 bits. The previous Vec<Vec<String>> keys
    // cloned every name into every state: 8 blocks with
    // 10_000-byte names, and even plain reversed-singleton
    // 8-block states, ran past a 20-30 s timeout in release
    // (2026-12-24 audit) -- a hang inside the existing bound,
    // reachable from score_planning. With u64 states a name is
    // copied once (for the plan) and the full 5_160_960-state
    // space is bounded, small, and fast to hash.
    let mut names: Vec<&str> = Vec::with_capacity(n_blocks);
    let mut id_of: HashMap<&str, u8> = HashMap::with_capacity(n_blocks);
    for stack in &start_key {
        for block in stack {
            id_of.insert(block.as_str(), names.len() as u8);
            names.push(block.as_str());
        }
    }
    const SEP: u8 = 8;
    // Stacks as fixed arrays; +1 slot because a table move
    // appends a stack before the emptied source is dropped.
    type BwStacks = [[u8; MAX_BW_BLOCKS]; MAX_BW_BLOCKS + 1];
    type BwLens = [usize; MAX_BW_BLOCKS + 1];
    fn encode(stacks: &BwStacks, lens: &BwLens, n_stacks: usize) -> u64 {
        let (mut key, mut pos) = (0u64, 0u64);
        for i in 0..n_stacks {
            if i > 0 {
                key |= (SEP as u64) << (4 * pos);
                pos += 1;
            }
            for &b in &stacks[i][..lens[i]] {
                key |= (b as u64) << (4 * pos);
                pos += 1;
            }
        }
        key | (pos << 60)
    }
    fn decode(state: u64) -> (BwStacks, BwLens, usize) {
        let n_syms = (state >> 60) as usize;
        let mut stacks: BwStacks = [[0; MAX_BW_BLOCKS]; MAX_BW_BLOCKS + 1];
        let mut lens: BwLens = [0; MAX_BW_BLOCKS + 1];
        let mut n_stacks = 1usize;
        for pos in 0..n_syms {
            let sym = ((state >> (4 * pos)) & 0xf) as u8;
            if sym == SEP {
                n_stacks += 1;
            } else {
                stacks[n_stacks - 1][lens[n_stacks - 1]] = sym;
                lens[n_stacks - 1] += 1;
            }
        }
        (stacks, lens, n_stacks)
    }
    /// `bw_apply` on ids: pop the block's stack, append a new
    /// stack at the end for "table" (`dest == None`) or push
    /// onto the destination stack, drop the emptied source
    /// keeping the relative order of the rest. `None` only if
    /// the block/destination is not a top (cannot happen for
    /// moves generated from the state's own tops; defensive,
    /// never a panic).
    fn apply(
        stacks: &BwStacks,
        lens: &BwLens,
        n_stacks: usize,
        block: u8,
        dest: Option<u8>,
    ) -> Option<(BwStacks, BwLens, usize)> {
        let src = (0..n_stacks).find(|&i| stacks[i][lens[i] - 1] == block)?;
        let (mut nxt, mut nxt_lens, mut nxt_stacks) = (*stacks, *lens, n_stacks);
        nxt_lens[src] -= 1;
        match dest {
            None => {
                nxt[nxt_stacks][0] = block;
                nxt_lens[nxt_stacks] = 1;
                nxt_stacks += 1;
            }
            Some(other) => {
                let dst = (0..n_stacks).find(|&i| i != src && stacks[i][lens[i] - 1] == other)?;
                nxt[dst][nxt_lens[dst]] = block;
                nxt_lens[dst] += 1;
            }
        }
        if nxt_lens[src] == 0 {
            for i in src..nxt_stacks - 1 {
                nxt[i] = nxt[i + 1];
                nxt_lens[i] = nxt_lens[i + 1];
            }
            nxt_stacks -= 1;
        }
        Some((nxt, nxt_lens, nxt_stacks))
    }
    let encode_key = |key: &[Vec<String>]| -> u64 {
        let mut stacks: BwStacks = [[0; MAX_BW_BLOCKS]; MAX_BW_BLOCKS + 1];
        let mut lens: BwLens = [0; MAX_BW_BLOCKS + 1];
        for (i, stack) in key.iter().enumerate() {
            lens[i] = stack.len();
            for (j, block) in stack.iter().enumerate() {
                stacks[i][j] = id_of[block.as_str()];
            }
        }
        encode(&stacks, &lens, key.len())
    };
    let start_state = encode_key(&start_key);
    let goal_state = encode_key(&goal_key);
    // state -> parent state (u64::MAX for the start; not a
    // valid encoding). The move is re-derived from the
    // parent/child pair during reconstruction, so the map
    // value is one u64. A multiply-xorshift hasher replaces
    // SipHash: keys are already well-mixed encodings, and
    // this map is the hot loop of the whole search.
    #[derive(Default)]
    struct BwHasher(u64);
    impl std::hash::Hasher for BwHasher {
        fn finish(&self) -> u64 {
            self.0 ^ (self.0 >> 33)
        }
        fn write(&mut self, bytes: &[u8]) {
            for &b in bytes {
                self.write_u64(b as u64);
            }
        }
        fn write_u64(&mut self, i: u64) {
            self.0 = (i ^ (i >> 33)).wrapping_mul(0xff51_afd7_ed55_8ccd);
        }
    }
    type BwPrev = HashMap<u64, u64, std::hash::BuildHasherDefault<BwHasher>>;
    let mut prev: BwPrev = HashMap::default();
    // Reserve this size's full bounded state count up front
    // (n! * 2^(n-1), capped by the budget): no rehashing
    // mid-search, peak memory is the declared bound, and
    // small searches do not allocate the 8-block table.
    let state_bound = (1..=n_blocks).product::<usize>() * (1usize << n_blocks.saturating_sub(1));
    prev.reserve(state_bound.min(MAX_BW_BFS_STATES));
    let mut q: Vec<u64> = Vec::with_capacity(state_bound.min(MAX_BW_BFS_STATES));
    q.push(start_state);
    let mut head = 0usize;
    prev.insert(start_state, u64::MAX);
    let mut visited = 1usize;
    while head < q.len() {
        let state = q[head];
        head += 1;
        let (stacks, lens, n_stacks) = decode(state);
        // Tops in stack order, exactly `bw_legal_moves` order.
        let mut tops = [0u8; MAX_BW_BLOCKS];
        for i in 0..n_stacks {
            tops[i] = stacks[i][lens[i] - 1];
        }
        for &block in &tops[..n_stacks] {
            // "table" first, then every other top in order.
            let dests = std::iter::once(None).chain(
                tops[..n_stacks]
                    .iter()
                    .filter(|&&other| other != block)
                    .map(|&other| Some(other)),
            );
            for dest in dests {
                let Some((nxt, nxt_lens, nxt_stacks)) =
                    apply(&stacks, &lens, n_stacks, block, dest)
                else {
                    continue;
                };
                let nxt_state = encode(&nxt, &nxt_lens, nxt_stacks);
                match prev.entry(nxt_state) {
                    std::collections::hash_map::Entry::Occupied(_) => continue,
                    std::collections::hash_map::Entry::Vacant(slot) => {
                        if visited >= MAX_BW_BFS_STATES {
                            return Err(format!(
                                "blocksworld BFS state budget exceeded \
                                 ({MAX_BW_BFS_STATES} states)"
                            ));
                        }
                        slot.insert(state);
                        visited += 1;
                    }
                }
                if nxt_state == goal_state {
                    // Reconstruct, re-deriving each move as the
                    // first legal move (in generation order)
                    // taking the parent to the child -- the
                    // same move discovery used, so the plan is
                    // byte-identical to the previous BFS.
                    let mut plan: Vec<(String, String)> = Vec::new();
                    let mut cur = nxt_state;
                    while cur != start_state {
                        let parent = match prev.get(&cur) {
                            Some(&parent) if parent != u64::MAX => parent,
                            _ => return Err("internal: blocksworld BFS path broken".to_string()),
                        };
                        let (ps, pl, pn) = decode(parent);
                        let mut ptops = [0u8; MAX_BW_BLOCKS];
                        for i in 0..pn {
                            ptops[i] = ps[i][pl[i] - 1];
                        }
                        let mut step = None;
                        'search: for &b in &ptops[..pn] {
                            let pdests = std::iter::once(None).chain(
                                ptops[..pn]
                                    .iter()
                                    .filter(|&&other| other != b)
                                    .map(|&other| Some(other)),
                            );
                            for d in pdests {
                                if let Some((ns, nl, nn)) = apply(&ps, &pl, pn, b, d) {
                                    if encode(&ns, &nl, nn) == cur {
                                        step = Some((b, d));
                                        break 'search;
                                    }
                                }
                            }
                        }
                        let (b, d) = match step {
                            Some(step) => step,
                            None => return Err("internal: blocksworld BFS path broken".to_string()),
                        };
                        plan.push((
                            names[b as usize].to_string(),
                            match d {
                                None => "table".to_string(),
                                Some(other) => names[other as usize].to_string(),
                            },
                        ));
                        cur = parent;
                    }
                    plan.reverse();
                    return Ok(Some(plan));
                }
                q.push(nxt_state);
            }
        }
    }
    Ok(None)
}

/// Loud wrapper over [`try_bw_bfs`] for callers with generated
/// (in-bound) states; panics with the typed message when the
/// search is refused. Callers holding forged/external states
/// must use [`try_bw_bfs`].
pub fn bw_bfs(start: &[Vec<String>], goal: &[Vec<String>]) -> Option<Vec<(String, String)>> {
    match try_bw_bfs(start, goal) {
        Ok(plan) => plan,
        Err(e) => panic!("{e}"),
    }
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
    // Fortify 2026-12-22: ASCII-only lowering is count-preserving.
    // Unicode to_lowercase can change char count (e.g. 'İ' -> two
    // chars), which previously disabled case-insensitive matching
    // for the WHOLE answer, so "MOVE A ONTO B İ" parsed no moves.
    // Move syntax is ASCII; non-ASCII content is form-invalid in
    // the scorer regardless.
    let lower: Vec<char> = chars.iter().map(|c| c.to_ascii_lowercase()).collect();
    let hay: &[char] = &lower;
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

/// Make a maze task. Typed path: `n` outside
/// `2..=MAX_MAZE_N` is an `Err`, never a panic or alloc abort
/// (2026-12-24 audit: n = 0/1 hit an assert, huge n panicked
/// inside `carve_maze` or aborted allocating its grid, and
/// `2 * n - 1` overflowed for n near usize::MAX). Valid sizes
/// produce byte-identical tasks as before.
pub fn try_make_maze_task(
    task_id: &str,
    n: usize,
    band: &str,
    rng: &mut PyRandom,
    seed: i64,
) -> Result<PlanningTask, String> {
    // n == 1 puts start and goal on the same cell: the
    // reference solution would be empty and score 0 against
    // itself (2026-12-20 audit). The generator bands use 5/9.
    if n < 2 {
        return Err(format!("maze task size n must be at least 2, got {n}"));
    }
    if n > MAX_MAZE_N {
        return Err(format!(
            "maze task size n must be at most {MAX_MAZE_N}, got {n}"
        ));
    }
    let grid = try_carve_maze(n, rng)?;
    let start = (1, 1);
    let goal_coord = n
        .checked_mul(2)
        .and_then(|v| v.checked_sub(1))
        .ok_or_else(|| format!("maze task size n too large, got {n}"))?;
    let goal = (goal_coord, goal_coord);
    let path = bfs_shortest(&grid, start, goal)
        .ok_or_else(|| "maze has no path (generator bug)".to_string())?;
    let reference_moves: Vec<String> = path.iter().map(|c| c.to_string()).collect();
    Ok(PlanningTask {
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
    })
}

/// Loud wrapper over [`try_make_maze_task`] for callers with
/// generated (in-bound) sizes; panics with the typed message
/// on a degenerate size. Callers holding a forged/external
/// size must use [`try_make_maze_task`].
pub fn make_maze_task(
    task_id: &str,
    n: usize,
    band: &str,
    rng: &mut PyRandom,
    seed: i64,
) -> PlanningTask {
    match try_make_maze_task(task_id, n, band, rng, seed) {
        Ok(task) => task,
        Err(e) => panic!("{e}"),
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
    // arithmetic produced punctuation/duplicate names. Fortify
    // 2026-12-22: the binding bound is lower -- generation runs
    // BFS over permutation-and-stacks states (n! * 2^(n-1):
    // 5 blocks: 1_920 states, 8: 5_160_960, 9: 92_897_280,
    // 26: astronomically many), so sizes
    // above 8 effectively never finished; and below 3 blocks no
    // plan of length >= 3 exists, so 200 attempts always failed.
    if !(3..=8).contains(&n_blocks) {
        return Err(format!(
            "blocksworld supports 3..=8 blocks (BFS state space), got {n_blocks}"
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
        // In-bound by the 3..=8 check above; a typed refusal
        // would be an internal bug, propagated not panicked.
        if let Some(plan) = try_bw_bfs(&start, &goal)? {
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
                    // `make_maze_task` always builds a Maze
                    // expectation; a mismatch is an internal
                    // bug surfaced as typed `Err` (this fn
                    // already returns `Result`), not a panic.
                    _ => return Err("internal: maze task without maze expectation".to_string()),
                };
                (t, key)
            } else {
                let t = make_bw_task(&task_id, size, band, &mut self.rng, self.seed)?;
                let key = match &t.expected {
                    Expected::Blocksworld { start, goal, .. } => {
                        format!("blocksworld|{size}|{start:?}|{goal:?}")
                    }
                    _ => {
                        return Err("internal: blocksworld task without blocksworld expectation"
                            .to_string())
                    }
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
                grid,
                start,
                goal,
                optimal_length: expected_optimal,
            },
        ) => {
            let moves = parse_maze_moves(answer);
            if !maze_answer_form_ok(answer) {
                return zero(true, moves.len());
            }
            let grid_chars: Vec<Vec<char>> = grid.iter().map(|r| r.chars().collect()).collect();
            // Fortify 2026-12-22: never trust the stored optimum.
            // An inflated optimal_length capped a longer-than-
            // optimal plan to 100; a zeroed one zeroed the true
            // reference; start == goal with claimed optimal 5
            // scored an empty answer 100. Recompute and require
            // both stored copies to agree with BFS.
            match bfs_shortest(&grid_chars, *start, *goal) {
                Some(path)
                    if path.len() == task.optimal_length && path.len() == *expected_optimal => {}
                _ => return zero(true, moves.len()),
            }
            let (reached, steps, illegal) = simulate_maze(&grid_chars, *start, *goal, &moves);
            (reached, steps, illegal, moves.len())
        }
        (
            "blocksworld",
            Expected::Blocksworld {
                start,
                goal,
                optimal_length: expected_optimal,
            },
        ) => {
            let moves = parse_bw_moves(answer);
            if !bw_answer_form_ok(answer) {
                return zero(true, moves.len());
            }
            // Same recomputation as maze. Fail closed above 8
            // blocks: BFS recomputation state space explodes and
            // make_bw_task cannot generate such tasks.
            let n_blocks: usize = start.iter().map(|s| s.len()).sum();
            if n_blocks > 8 {
                return zero(true, moves.len());
            }
            // Typed path: a refused search (forged oversize
            // goal names/states) fails closed as zero, never a
            // panic or an unbounded search in the scorer.
            match try_bw_bfs(start, goal) {
                Ok(Some(plan))
                    if plan.len() == task.optimal_length && plan.len() == *expected_optimal => {}
                _ => return zero(true, moves.len()),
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
    // Degenerate already-at-goal record: empty plan is optimal
    // only when the (now recomputed) optimum is really 0.
    let score = if actual == 0 {
        if task.optimal_length == 0 {
            100.0
        } else {
            0.0
        }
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
    // Fortify 2026-12-22: Spearman is Pearson correlation of the
    // average ranks. The classic 1 - 6*d2/(n(n^2-1)) shortcut is
    // equal only WITHOUT ties: with ties it returned -0.8 for a
    // perfectly anti-monotone pair (true -1) and a spurious 0.5
    // when one side was all-tied (undefined). Zero rank variance
    // on either side is undefined -> None. (Diverges from the
    // Python original exactly in the tied cases it got wrong.)
    let n = models.len() as f64;
    let mean_a: f64 = models.iter().map(|m| ra[m]).sum::<f64>() / n;
    let mean_b: f64 = models.iter().map(|m| rb[m]).sum::<f64>() / n;
    let cov: f64 = models
        .iter()
        .map(|m| (ra[m] - mean_a) * (rb[m] - mean_b))
        .sum();
    let var_a: f64 = models.iter().map(|m| (ra[m] - mean_a).powi(2)).sum();
    let var_b: f64 = models.iter().map(|m| (rb[m] - mean_b).powi(2)).sum();
    if var_a == 0.0 || var_b == 0.0 {
        return None;
    }
    Some(py_round(cov / (var_a * var_b).sqrt(), 4))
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
        // Ties in both, reversed: Pearson-on-average-ranks is
        // exactly -1 (fortify 2026-12-22; the d2 shortcut and
        // the Python original gave -0.8 here).
        assert_eq!(spearman(&a, &rev), Some(-1.0));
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
        let mut parts: Vec<String> = Vec::new();
        for seed in 0..20i64 {
            let mut gen = PlanningTaskGenerator::new(seed);
            for band in ["small", "medium", "large"] {
                let task = gen.next_task(band).unwrap();
                parts.push(task.prompt);
                parts.push(task.reference_solution);
                parts.push(task.task_id);
            }
        }
        let h = engine_core::fnv1a_of(parts.iter().flat_map(|s| s.bytes().chain([0xff])));
        assert_eq!(h, 0xedb7272518c20ab5);
    }

    #[test]
    fn fortify_20261222_regressions() {
        // Wall start/goal: no zero-length success, no expansion.
        let wall = vec![vec!['#']];
        assert_eq!(bfs_shortest(&wall, (0, 0), (0, 0)), None);
        assert_eq!(simulate_maze(&wall, (0, 0), (0, 0), &[]), (false, 0, true));
        let grid = vec![vec!['#', ' '], vec![' ', 'G']];
        assert_eq!(bfs_shortest(&grid, (0, 0), (1, 1)), None);
        // Stored optimum is recomputed, never trusted.
        let mut gen = PlanningTaskGenerator::new(7);
        let task = gen.next_task("small").unwrap();
        let mut inflated = task.clone();
        inflated.optimal_length += 2;
        assert_eq!(
            score_planning(&task.reference_solution, &inflated).score,
            0.0
        );
        let mut zeroed = task.clone();
        zeroed.optimal_length = 0;
        assert_eq!(score_planning(&task.reference_solution, &zeroed).score, 0.0);
        // Empty answer on start == goal with claimed optimal 5.
        let degen = PlanningTask {
            task_id: "d".into(),
            kind: "maze".into(),
            band: "small".into(),
            size: 5,
            prompt: String::new(),
            reference_solution: String::new(),
            reference_moves: vec![],
            optimal_length: 5,
            expected: Expected::Maze {
                grid: vec!["S".into()],
                start: (0, 0),
                goal: (0, 0),
                optimal_length: 5,
            },
            seed: 0,
        };
        assert_eq!(score_planning("", &degen).score, 0.0);
        assert_eq!(score_planning(",,,", &degen).score, 0.0);
        // Genuine degenerate (optimal really 0) still scores 100.
        let mut genuine = degen.clone();
        genuine.optimal_length = 0;
        if let Expected::Maze { optimal_length, .. } = &mut genuine.expected {
            *optimal_length = 0;
        }
        assert_eq!(score_planning("", &genuine).score, 100.0);
        // Duplicate / "table" block names are invalid states.
        let dup = vec![vec!["A".to_string()], vec!["A".to_string()]];
        assert!(bw_legal_moves(&dup).is_empty());
        assert_eq!(bw_apply(&dup, &("A".into(), "table".into())), None);
        assert_eq!(bw_bfs(&dup, &dup), None);
        let tbl = vec![vec!["table".to_string()], vec!["A".to_string()]];
        assert_eq!(bw_apply(&tbl, &("A".into(), "table".into())), None);
        // Mismatched block sets rejected without search.
        let a = vec![vec!["A".to_string()]];
        let b = vec![vec!["B".to_string()]];
        assert_eq!(bw_bfs(&a, &b), None);
        // Unicode lowercase expansion no longer kills parsing.
        assert_eq!(
            parse_bw_moves("MOVE A ONTO B \u{130}"),
            vec![("A".to_string(), "B".to_string())]
        );
        // Blocksworld generation bounds are the feasible ones.
        for nb in [0usize, 1, 2, 9, 26] {
            assert!(make_bw_task(
                "x",
                nb,
                "large",
                &mut engine_core::pyrng::PyRandom::seed_i128(5),
                5
            )
            .is_err());
        }
        // Spearman: all-tied side is undefined, not 0.5.
        let tied: Vec<(String, f64)> =
            vec![("a".into(), 1.0), ("b".into(), 1.0), ("c".into(), 1.0)];
        let ok: Vec<(String, f64)> = vec![("a".into(), 1.0), ("b".into(), 2.0), ("c".into(), 3.0)];
        assert_eq!(spearman(&tied, &ok), None);
        assert_eq!(spearman(&ok, &ok), Some(1.0));
    }

    use engine_core::json_has_bare_nonfinite_token as bare_nonfinite_20261220;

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
            (s.len(), engine_core::fnv1a(&s)),
            (320, 9400899640665534044),
            "{s}"
        );
    }
    #[test]
    fn degenerate_maze_sizes_are_typed_errors_never_panics() {
        // 2026-12-24 audit: carve_maze(0) and n > (MAX-1)/2
        // panicked on asserts; merely-huge n (513..=1_000_000
        // and beyond) passed the asserts and aborted allocating
        // a (2n+1)^2 grid. All are typed Err now, RNG untouched.
        for n in [
            0usize,
            MAX_MAZE_N + 1,
            1_000,
            1_000_000,
            1usize << 62,
            usize::MAX - 1,
            usize::MAX,
        ] {
            let mut rng = engine_core::pyrng::PyRandom::seed_i128(9);
            let mut fresh = engine_core::pyrng::PyRandom::seed_i128(9);
            assert!(try_carve_maze(n, &mut rng).is_err(), "carve n={n}");
            assert_eq!(rng.random(), fresh.random(), "RNG advanced on Err n={n}");
        }
        for n in [0usize, 1, MAX_MAZE_N + 1, 1_000_000, usize::MAX] {
            assert!(
                try_make_maze_task(
                    "t",
                    n,
                    "small",
                    &mut engine_core::pyrng::PyRandom::seed_i128(9),
                    9
                )
                .is_err(),
                "make n={n}"
            );
        }
        // Boundary size still carves, at the declared dims.
        let grid =
            try_carve_maze(MAX_MAZE_N, &mut engine_core::pyrng::PyRandom::seed_i128(9)).unwrap();
        assert_eq!(grid.len(), 2 * MAX_MAZE_N + 1);
        assert!(grid.iter().all(|row| row.len() == 2 * MAX_MAZE_N + 1));
        assert_eq!(grid[1][1], 'S');
        assert_eq!(grid[2 * MAX_MAZE_N - 1][2 * MAX_MAZE_N - 1], 'G');
    }

    #[test]
    fn try_maze_paths_match_loud_wrappers_on_valid_sizes() {
        for n in 1..=13usize {
            for seed in [0i128, 7, 42] {
                let typed =
                    try_carve_maze(n, &mut engine_core::pyrng::PyRandom::seed_i128(seed)).unwrap();
                let wrapped = carve_maze(n, &mut engine_core::pyrng::PyRandom::seed_i128(seed));
                assert_eq!(typed, wrapped, "carve n={n} seed={seed}");
            }
        }
        for n in 2..=13usize {
            let typed = try_make_maze_task(
                "t",
                n,
                "small",
                &mut engine_core::pyrng::PyRandom::seed_i128(7),
                7,
            )
            .unwrap();
            let wrapped = make_maze_task(
                "t",
                n,
                "small",
                &mut engine_core::pyrng::PyRandom::seed_i128(7),
                7,
            );
            assert_eq!(typed.to_json(), wrapped.to_json(), "make n={n}");
            assert_eq!(typed.prompt, wrapped.prompt, "make prompt n={n}");
        }
    }

    #[test]
    #[should_panic(expected = "1..=512")]
    fn carve_maze_zero_rejected_loudly() {
        let _ = carve_maze(0, &mut engine_core::pyrng::PyRandom::seed_i128(3));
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

    #[test]
    fn bw_bfs_oversize_search_is_typed_err_never_hang() {
        // 2026-12-24 audit: the public bw_bfs had no bound, so
        // a forged 9/12-block search (7.1M / 28.1B ordered
        // partitions) hung or aborted on allocation; only the
        // callers were bounded. Search-needing oversize inputs
        // are typed Err now, at any size, before searching.
        let singletons = |n: usize| -> Stacks { (0..n).map(|i| vec![format!("B{i}")]).collect() };
        for n in [MAX_BW_BLOCKS + 1, 12, 100, 1_000] {
            let start = singletons(n);
            let mut goal = start.clone();
            goal.reverse();
            let err = try_bw_bfs(&start, &goal).unwrap_err();
            assert!(err.contains("at most 8 blocks"), "n={n}: {err}");
            // No-search answers keep their previous values at
            // any size: identity is Some([]), mismatch/invalid
            // are None -- none of them starts a search.
            assert_eq!(try_bw_bfs(&start, &start).unwrap(), Some(Vec::new()));
            let mut mismatched = start.clone();
            mismatched[0] = vec!["ZZ".to_string()];
            assert_eq!(try_bw_bfs(&start, &mismatched).unwrap(), None);
            let mut dup = start.clone();
            dup[1] = dup[0].clone();
            assert_eq!(try_bw_bfs(&dup, &dup).unwrap(), None);
        }
        // Budget constant is exactly the 8-block state count:
        // a permutation of the blocks (8!) cut into stacks at
        // any subset of the 7 gaps (2^7).
        let factorial: usize = (1..=MAX_BW_BLOCKS).product();
        assert_eq!(factorial * (1 << (MAX_BW_BLOCKS - 1)), MAX_BW_BFS_STATES);
    }

    #[test]
    #[should_panic(expected = "at most 8 blocks")]
    fn bw_bfs_oversize_rejected_loudly() {
        let start: Stacks = (0..9).map(|i| vec![format!("B{i}")]).collect();
        let mut goal = start.clone();
        goal.reverse();
        let _ = bw_bfs(&start, &goal);
    }

    #[test]
    fn try_bw_bfs_matches_wrapper_and_long_names_do_not_amplify() {
        // Valid searches: typed == wrapper, and renaming every
        // block to a 10_000-byte name changes only the names in
        // the plan (interning), never its structure or length.
        let mut rng = engine_core::pyrng::PyRandom::seed_i128(42);
        // Random pairs to 7 blocks (8-block worst case is the
        // full 5_160_960-state space, too slow for a unit test
        // in debug; structured 8-block cases below cover it).
        for n in 3..=7usize {
            let blocks: Vec<String> = (0..n)
                .map(|i| ((b'A' + i as u8) as char).to_string())
                .collect();
            for _ in 0..if n == 7 { 3 } else { 10 } {
                let start = random_partition(&blocks, &mut rng);
                let goal = random_partition(&blocks, &mut rng);
                let typed = try_bw_bfs(&start, &goal).unwrap();
                assert_eq!(typed, bw_bfs(&start, &goal), "n={n}");
                let rename = |stacks: &Stacks| -> Stacks {
                    stacks
                        .iter()
                        .map(|s| {
                            s.iter()
                                .map(|b| format!("{b}{}", "x".repeat(10_000)))
                                .collect()
                        })
                        .collect()
                };
                let long = try_bw_bfs(&rename(&start), &rename(&goal))
                    .unwrap()
                    .map(|plan| {
                        plan.iter()
                            .map(|(b, d)| {
                                (
                                    b.chars().next().unwrap().to_string(),
                                    if d == "table" {
                                        d.clone()
                                    } else {
                                        d.chars().next().unwrap().to_string()
                                    },
                                )
                            })
                            .collect::<Vec<_>>()
                    });
                assert_eq!(long, typed, "long names n={n}");
            }
        }
        // Structured 8-block: reversed tower, plain and with
        // 10_000-byte names, same plan structure.
        let tower: Stacks = vec![(0..8).map(|i| format!("B{i}")).collect()];
        let mut rev = tower.clone();
        rev[0].reverse();
        let typed = try_bw_bfs(&tower, &rev).unwrap();
        assert_eq!(typed, bw_bfs(&tower, &rev));
        assert_eq!(typed.as_ref().map(|plan| plan.len()), Some(8));
    }
}
