//! AGI-necessity budget root (agi-budget-v1, 2026-12-28).
//!
//! Root 4, different root after root 3 (graded width) passed its locked
//! bars but independent review refuted "budget = beam width" as a
//! capability measure: lookahead depth `h=20` at width 1 solved 100/100,
//! exact DP with state merging solved 300/300, and a cumulative width-32
//! budget actually ran 108 width-units of beams. This root therefore
//! defines budget as TOTAL WORK UNITS, charged to every declared solver
//! class by instrumented counters, not by a width label:
//!
//! * 1 unit per edge relaxation examined (beam candidate generation,
//!   lookahead expansion, DP transition, schema edge inspection);
//! * 1 unit per state-merge / merge-compare operation (DP insertion,
//!   merging-beam deduplication);
//! * 1 unit per memo lookup (hit or miss; a miss additionally pays its
//!   edge expansions, so memoised lookahead is charged as the DP it is);
//! * selection charge `n * ceil(log2(keep+1))` for heap top-`keep`
//!   selection among `n` candidates (declared approximation of
//!   comparison count; array-indexed DP merge / memo lookup are O(1)
//!   pseudocode operations charged 1 each), and
//!   `ceil(log2(heap+1))` per heap push/pop in best-first search.
//!
//! The graded curve is cumulative by construction: a task succeeds at
//! budget `B` iff some solver in the declared portfolio succeeds with
//! charged work `<= B` (equivalently `min_work_success <= B`). The
//! candidate set only grows with `B`, so success is monotone in `B`
//! (proved abstractly in `rust/lean/AgiBudget.lean`). Plain single-solver
//! success is NOT claimed monotone. The capability estimate is the
//! smallest budget reaching a declared success threshold, reported with
//! a Wilson-interval uncertainty band on a larger locked denominator,
//! never as a bare point.
//!
//! Success is GREEDY-STAGE correctness (optimal-reward path on every
//! board, given the correct honest prefix), as in root 3: final-answer
//! equality is not monotone (downstream collision luck) and is not the
//! graded quantity. Work counted is greedy-stage work; the other six
//! stages are solved exactly by every solver here and their common cost
//! is a declared excluded constant, as is scorer work (optimal totals)
//! and prompt parsing. That exclusion is a stated boundary, not a
//! hidden discount: it shifts every solver by the same constant and
//! cannot change which solver is cheapest, but absolute work numbers
//! are greedy-stage units, not whole-task units.
//!
//! Attacks are first-class: lookahead depths, DP merging (forward and
//! backward), merging beams, best-first/A* variants, backward beams,
//! unmemoised tree lookahead (charged its exponential tree, aborted at
//! a declared cap), and schema solvers (constant, lexicographic,
//! min/max-immediate, seeded-random path) are all run and charged by
//! the same counters. A solver outside the portfolio that succeeds at
//! low charged work at a high rate is a HOLE and kills this root's
//! claim; it is never silently absorbed into the portfolio.
//!
//! Honest boundary: no real model is measured, no theorem binds this
//! Rust module to capabilities (the premise `work-needed ->
//! capability` is an explicit open hypothesis in Lean), accounting
//! soundness holds only for the declared solver class whose operations
//! pass through these counters (an undeclared solver with uncharged
//! work refutes any unconditional reading; refuted in Lean), and there
//! is no CLI/leaderboard caller yet (module-in-crate, wiring
//! incomplete). Product headline stays refused: memorisation ruler
//! pass 0/11, fail 11/11, unknown 0/11. Locked denominator, bars and
//! key fingerprint: `root4/LOCK.md` in the round docs, hashed before
//! measurement.

use crate::agi_composite::{
    decode_stage, parse_prompt, solve_plain, CompositeTask, StageData, Technique,
};
use std::collections::BinaryHeap;

/// Budgets (work units) swept by the graded curve.
pub const BUDGETS: [u64; 25] = [
    0, 100, 250, 500, 750, 1000, 1250, 1500, 2000, 2500, 3000, 3500, 4000, 4500, 5000, 5500, 6000,
    6250, 6500, 7000, 8000, 10000, 15000, 25000, 50000,
];

/// Instrumented work account. Total work is the sum of components;
/// every solver class pays through the same counters.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WorkAccount {
    /// Edge relaxations examined.
    pub edge: u64,
    /// State-merge / merge-compare operations.
    pub merge_compare: u64,
    /// Memo lookups (hit or miss).
    pub memo_lookup: u64,
    /// Selection/sorting/heap comparison charge (declared approx.).
    pub selection: u64,
}

impl WorkAccount {
    /// Total charged work units.
    pub fn total(&self) -> u64 {
        self.edge + self.merge_compare + self.memo_lookup + self.selection
    }
    /// Selection charge: heap top-`keep` selection among `n`
    /// candidates costs about `n * ceil(log2(keep+1))` comparisons
    /// (declared approximation; array-indexed DP merge and memo
    /// lookup are O(1) pseudocode operations charged 1 each).
    fn charge_selection(&mut self, n: usize, keep: usize) {
        if n > 1 {
            let k = keep.min(n).max(1);
            let bits = (usize::BITS - k.leading_zeros()) as u64;
            self.selection += n as u64 * bits;
        }
    }
    fn charge_heap_op(&mut self, heap_len: usize) {
        if heap_len > 1 {
            self.selection += (usize::BITS - heap_len.leading_zeros()) as u64;
        } else {
            self.selection += 1;
        }
    }
}

/// A declared solver. Portfolio solvers define the curve; attack
/// solvers are evaluated separately and are NOT in the portfolio.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Solver {
    /// Schema: guess stage value 0 without reading boards.
    Constant,
    /// Schema: always take the smallest destination node.
    Lexicographic,
    /// Schema: always take the smallest immediate reward edge.
    MinImmediate,
    /// Schema: seeded pseudo-random path (seed fixed per solver).
    RandomPath(u64),
    /// Beam search, no state merging unless `merge`, lookahead depth
    /// `h` memoised and charged, optional reversed tie-break.
    Beam {
        /// Beam width.
        width: usize,
        /// Lookahead depth.
        h: usize,
        /// Deduplicate candidates by node (state merging).
        merge: bool,
        /// Reverse lexicographic tie-break.
        reverse_tie: bool,
    },
    /// Exact forward DP with state merging.
    DpForward,
    /// Exact backward DP (value table from the last layer).
    DpBackward,
    /// Best-first search, heuristic = cumulative + lookahead `h`,
    /// stops when charged work exceeds `work_cap`, returns best
    /// complete path found (failure if none).
    BestFirst {
        /// Lookahead depth of the heuristic.
        h: usize,
        /// Charged-work cap at which expansion stops.
        work_cap: u64,
    },
    /// A*-style best-first with exact remaining-value bound from
    /// memoised full lookahead (charged); first complete path popped
    /// is optimal.
    BestFirstExact,
    /// Backward beam from the last layer, width `width`, no lookahead;
    /// fails if no retained suffix starts at the start node.
    BackwardBeam {
        /// Beam width.
        width: usize,
    },
    /// Beam with UNMEMOISED tree lookahead: charged the full search
    /// tree, aborted (failure) once charged work exceeds `work_cap`.
    TreeBeam {
        /// Beam width.
        width: usize,
        /// Lookahead depth.
        h: usize,
        /// Charged-work cap at which the solver aborts.
        work_cap: u64,
    },
}

impl Solver {
    /// Human-readable solver name for reports.
    pub fn name(&self) -> String {
        match self {
            Solver::Constant => "constant".into(),
            Solver::Lexicographic => "lexicographic".into(),
            Solver::MinImmediate => "min-immediate".into(),
            Solver::RandomPath(s) => format!("random-path-{s}"),
            Solver::Beam {
                width,
                h,
                merge,
                reverse_tie,
            } => format!(
                "beam-w{width}-h{h}{}{}",
                if *merge { "-merge" } else { "" },
                if *reverse_tie { "-revtie" } else { "" }
            ),
            Solver::DpForward => "dp-forward".into(),
            Solver::DpBackward => "dp-backward".into(),
            Solver::BestFirst { h, work_cap } => format!("bestfirst-h{h}-cap{work_cap}"),
            Solver::BestFirstExact => "bestfirst-exact".into(),
            Solver::BackwardBeam { width } => format!("backward-beam-w{width}"),
            Solver::TreeBeam { width, h, work_cap } => {
                format!("tree-beam-w{width}-h{h}-cap{work_cap}")
            }
        }
    }
}

/// Declared portfolio defining the cumulative curve. Frozen in the
/// yellow lock; attack solvers below are deliberately excluded.
pub fn portfolio() -> Vec<Solver> {
    let mut out = vec![Solver::Constant, Solver::Lexicographic];
    for width in [1usize, 2, 4, 8, 16, 32] {
        for h in [0usize, 1, 2, 3, 5, 20] {
            out.push(Solver::Beam {
                width,
                h,
                merge: false,
                reverse_tie: false,
            });
        }
    }
    for width in [1usize, 2, 4, 8] {
        for h in [0usize, 1] {
            out.push(Solver::Beam {
                width,
                h,
                merge: true,
                reverse_tie: false,
            });
        }
    }
    out.push(Solver::DpForward);
    out
}

/// Held-out attack solvers, charged by the same counters, NOT in the
/// portfolio. Success at low charged work here is a hole.
pub fn attack_solvers() -> Vec<Solver> {
    vec![
        Solver::MinImmediate,
        Solver::RandomPath(1),
        Solver::RandomPath(7),
        Solver::DpBackward,
        Solver::BestFirstExact,
        Solver::BestFirst {
            h: 1,
            work_cap: 1500,
        },
        Solver::BestFirst {
            h: 3,
            work_cap: 1500,
        },
        Solver::BestFirst {
            h: 3,
            work_cap: 3000,
        },
        Solver::BackwardBeam { width: 4 },
        Solver::BackwardBeam { width: 16 },
        Solver::Beam {
            width: 4,
            h: 1,
            merge: false,
            reverse_tie: true,
        },
        Solver::Beam {
            width: 8,
            h: 2,
            merge: true,
            reverse_tie: true,
        },
        Solver::TreeBeam {
            width: 1,
            h: 5,
            work_cap: 200_000,
        },
        Solver::TreeBeam {
            width: 1,
            h: 10,
            work_cap: 200_000,
        },
    ]
}

/// Outcome of one solver on one task (greedy stage).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SolverOutcome {
    /// Solver that ran.
    pub solver: Solver,
    /// Optimal-reward path found on every board.
    pub stage_correct: bool,
    /// Charged work account.
    pub account: WorkAccount,
}

impl SolverOutcome {
    /// Total charged work units.
    pub fn work(&self) -> u64 {
        self.account.total()
    }
}

/// Edges indexed [step][src] -> [(dst, reward)].
type BoardMap = Vec<Vec<Vec<(usize, i64)>>>;

struct Boards {
    d: usize,
    w: usize,
    starts: Vec<usize>,
    maps: Vec<BoardMap>,
    optimal: Vec<i64>,
    exact_stage_value: i64,
}

fn modu(x: i64, p: i64) -> i64 {
    x.rem_euclid(p)
}

/// Extract decoded greedy boards given the correct honest prefix.
fn greedy_boards(prompt: &str) -> Option<Boards> {
    let stages = parse_prompt(prompt)?;
    let mut vprev = 0i64;
    for st in &stages {
        let k = modu(st.a * vprev + st.b, st.p);
        let plain = decode_stage(&st.data, st.p, k);
        let v = solve_plain(&plain, st.p)?;
        if st.technique == Technique::Greedy {
            let StageData::Greedy {
                w,
                d,
                starts,
                edges,
                ..
            } = &plain
            else {
                return None;
            };
            let mut maps = Vec::new();
            for board in 0..starts.len() {
                let mut map: BoardMap = vec![vec![Vec::new(); *w]; *d];
                for &(b, step, u, dst, reward) in edges {
                    if b == board {
                        if step >= *d || u >= *w || dst >= *w {
                            return None;
                        }
                        map[step][u].push((dst, reward));
                    }
                }
                for layer in map.iter_mut() {
                    for outs in layer.iter_mut() {
                        outs.sort();
                    }
                }
                maps.push(map);
            }
            // Scorer-side optimal totals (excluded from solver work,
            // declared): exact DP per board.
            let mut optimal = Vec::new();
            for (board, map) in maps.iter().enumerate() {
                let mut state: Vec<Option<i64>> = vec![None; *w];
                state[starts[board]] = Some(0);
                for step in 0..*d {
                    let mut next: Vec<Option<i64>> = vec![None; *w];
                    for (node, cum) in state.iter().enumerate() {
                        if let Some(cum) = cum {
                            for &(dst, reward) in &map[step][node] {
                                let cand = cum + reward;
                                next[dst] = Some(next[dst].map_or(cand, |c: i64| c.max(cand)));
                            }
                        }
                    }
                    if next.iter().all(|x| x.is_none()) {
                        return None;
                    }
                    state = next;
                }
                optimal.push(state.into_iter().flatten().max()?);
            }
            return Some(Boards {
                d: *d,
                w: *w,
                starts: starts.clone(),
                maps,
                optimal,
                exact_stage_value: v,
            });
        }
        vprev = v;
    }
    None
}

/// Memoised lookahead, charged: 1 per lookup, 1 per edge expanded on
/// a miss. This is a DP and is charged as one.
fn lookahead(
    map: &BoardMap,
    step: usize,
    node: usize,
    len: usize,
    memo: &mut [i64],
    acc: &mut WorkAccount,
) -> i64 {
    if len == 0 || step >= map.len() || node >= 16 {
        return 0;
    }
    acc.memo_lookup += 1;
    let idx = ((step * 16) + node) * 21 + len.min(20);
    if memo[idx] != i64::MIN {
        return memo[idx];
    }
    let mut best = 0i64;
    for &(dst, r) in &map[step][node] {
        acc.edge += 1;
        let cand = r + lookahead(map, step + 1, dst, len - 1, memo, acc);
        if cand > best {
            best = cand;
        }
    }
    memo[idx] = best;
    best
}

fn new_memo(d: usize) -> Vec<i64> {
    vec![i64::MIN; (d + 1) * 16 * 21]
}

/// Unmemoised tree lookahead, charged per edge; `Err(())` once the
/// charged work exceeds `cap` (solver aborts, declared failure).
fn lookahead_tree(
    map: &BoardMap,
    step: usize,
    node: usize,
    len: usize,
    acc: &mut WorkAccount,
    cap: u64,
) -> Result<i64, ()> {
    if len == 0 {
        return Ok(0);
    }
    if acc.total() > cap {
        return Err(());
    }
    if step >= map.len() || node >= map[step].len() {
        return Ok(0);
    }
    {
        let outs = &map[step][node];
        {
            let mut best = i64::MIN;
            for &(dst, r) in outs {
                acc.edge += 1;
                let cand = r + lookahead_tree(map, step + 1, dst, len - 1, acc, cap)?;
                if cand > best {
                    best = cand;
                }
            }
            Ok(if best == i64::MIN { 0 } else { best })
        }
    }
}

/// Beam search on one board, charged. Paths packed 4 bits/node
/// (node ids < 16, depth <= 15 in generated tiers; checked).
fn beam_board(
    map: &BoardMap,
    start: usize,
    d: usize,
    width: usize,
    h: usize,
    merge: bool,
    reverse_tie: bool,
    acc: &mut WorkAccount,
) -> Option<i64> {
    if width == 0 || d > 15 || start >= 16 {
        return None;
    }
    let mut beam: Vec<(i64, usize, u64)> = vec![(0, start, 0)];
    let mut memo = new_memo(d);
    for step in 0..d {
        let shift = 4 * (14 - step);
        let mut cand: Vec<(i64, i64, usize, u64)> = Vec::new();
        for &(cum, node, packed) in &beam {
            for &(dst, reward) in &map[step][node] {
                if dst >= 16 {
                    return None;
                }
                acc.edge += 1;
                let ncum = cum + reward;
                let score =
                    ncum + lookahead(map, step + 1, dst, h.min(d - step - 1), &mut memo, acc);
                cand.push((score, ncum, dst, packed | ((dst as u64) << shift)));
            }
        }
        if cand.is_empty() {
            return None;
        }
        acc.charge_selection(cand.len(), width);
        cand.sort_by(|a, b| {
            b.0.cmp(&a.0).then(b.1.cmp(&a.1)).then(if reverse_tie {
                b.3.cmp(&a.3)
            } else {
                a.3.cmp(&b.3)
            })
        });
        if merge {
            acc.merge_compare += cand.len() as u64;
            let mut seen = [false; 16];
            cand.retain(|c| {
                if seen[c.2] {
                    false
                } else {
                    seen[c.2] = true;
                    true
                }
            });
        }
        cand.truncate(width);
        beam = cand
            .into_iter()
            .map(|(_, cum, node, packed)| (cum, node, packed))
            .collect();
    }
    acc.charge_selection(beam.len(), 1);
    beam.into_iter().map(|(cum, _, _)| cum).max()
}

/// Tree-lookahead beam on one board (attack), charged its full tree.
fn tree_beam_board(
    map: &BoardMap,
    start: usize,
    d: usize,
    width: usize,
    h: usize,
    cap: u64,
    acc: &mut WorkAccount,
) -> Option<i64> {
    if width == 0 {
        return None;
    }
    let mut beam: Vec<(i64, usize)> = vec![(0, start)];
    for step in 0..d {
        let mut cand: Vec<(i64, i64, usize)> = Vec::new();
        for &(cum, node) in &beam {
            for &(dst, reward) in &map[step][node] {
                acc.edge += 1;
                let ncum = cum + reward;
                let la = lookahead_tree(map, step + 1, dst, h.min(d - step - 1), acc, cap).ok()?;
                cand.push((ncum + la, ncum, dst));
            }
        }
        if cand.is_empty() {
            return None;
        }
        acc.charge_selection(cand.len(), width);
        cand.sort_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)).then(a.2.cmp(&b.2)));
        cand.truncate(width);
        beam = cand.into_iter().map(|(_, cum, node)| (cum, node)).collect();
    }
    beam.into_iter().map(|(cum, _)| cum).max()
}

/// Exact forward DP on one board, charged per relaxation + merge.
fn dp_forward_board(
    map: &BoardMap,
    start: usize,
    d: usize,
    w: usize,
    acc: &mut WorkAccount,
) -> Option<i64> {
    let mut state: Vec<Option<i64>> = vec![None; w];
    state[start] = Some(0);
    for step in 0..d {
        let mut next: Vec<Option<i64>> = vec![None; w];
        for (node, cum) in state.iter().enumerate() {
            if let Some(cum) = cum {
                for &(dst, reward) in &map[step][node] {
                    acc.edge += 1;
                    acc.merge_compare += 1;
                    let cand = cum + reward;
                    next[dst] = Some(next[dst].map_or(cand, |c: i64| c.max(cand)));
                }
            }
        }
        if next.iter().all(|x| x.is_none()) {
            return None;
        }
        state = next;
    }
    let live = state.iter().flatten().count();
    acc.charge_selection(live, 1);
    state.into_iter().flatten().max()
}

/// Exact backward DP on one board, charged per relaxation + merge,
/// including reconstruction inspections.
fn dp_backward_board(
    map: &BoardMap,
    start: usize,
    d: usize,
    w: usize,
    acc: &mut WorkAccount,
) -> Option<i64> {
    // value[step][node] = max remaining reward from node at step.
    let mut value: Vec<Vec<i64>> = vec![vec![0; w]; d + 1];
    for step in (0..d).rev() {
        for node in 0..w {
            let mut best: Option<i64> = None;
            {
                for &(dst, reward) in &map[step][node] {
                    acc.edge += 1;
                    acc.merge_compare += 1;
                    let cand = reward + value[step + 1][dst];
                    best = Some(best.map_or(cand, |b: i64| b.max(cand)));
                }
            }
            value[step][node] = best.unwrap_or(i64::MIN / 2);
        }
    }
    // Reconstruction: inspect outgoing edges at each step.
    let mut node = start;
    let mut total = 0i64;
    for step in 0..d {
        let outs = &map[step][node];
        if outs.is_empty() {
            return None;
        }
        let mut best: Option<(i64, usize, i64)> = None;
        for &(dst, reward) in outs {
            acc.edge += 1;
            let cand = reward + value[step + 1][dst];
            if best.is_none_or(|(b, _, _)| cand > b) {
                best = Some((cand, dst, reward));
            }
        }
        let (_, dst, reward) = best?;
        total += reward;
        node = dst;
    }
    Some(total)
}

/// Best-first search on one board, charged (edges, lookahead, heap).
/// `exact_bound`: heuristic is the exact remaining value (memoised
/// full lookahead), so the first complete path popped is optimal and
/// search stops there. Otherwise heuristic depth `h`, expansion stops
/// when charged work exceeds `cap`, best complete path found wins.
fn best_first_board(
    map: &BoardMap,
    start: usize,
    d: usize,
    h: usize,
    cap: u64,
    exact_bound: bool,
    acc: &mut WorkAccount,
) -> Option<i64> {
    // Heap entry: (score, cum, step, node). Max-heap by score.
    let mut heap: BinaryHeap<(i64, i64, usize, usize)> = BinaryHeap::new();
    let mut memo = new_memo(d);
    let h0 = if exact_bound { d } else { h.min(d) };
    let s0 = lookahead(map, 0, start, h0, &mut memo, acc);
    acc.charge_heap_op(heap.len());
    heap.push((s0, 0, 0, start));
    let mut best_complete: Option<i64> = None;
    while let Some((_, cum, step, node)) = heap.pop() {
        acc.charge_heap_op(heap.len());
        if step == d {
            if exact_bound {
                return Some(cum);
            }
            best_complete = Some(best_complete.map_or(cum, |b: i64| b.max(cum)));
            continue;
        }
        if !exact_bound && acc.total() > cap {
            break;
        }
        {
            for &(dst, reward) in &map[step][node] {
                acc.edge += 1;
                let ncum = cum + reward;
                let len = if exact_bound {
                    d - step - 1
                } else {
                    h.min(d - step - 1)
                };
                let score = ncum + lookahead(map, step + 1, dst, len, &mut memo, acc);
                acc.charge_heap_op(heap.len());
                heap.push((score, ncum, step + 1, dst));
            }
        }
    }
    best_complete
}

/// Backward beam on one board (attack), charged. Suffixes from every
/// last-layer node; fails if none retained starts at `start`.
fn backward_beam_board(
    map: &BoardMap,
    start: usize,
    d: usize,
    w: usize,
    width: usize,
    acc: &mut WorkAccount,
) -> Option<i64> {
    if width == 0 {
        return None;
    }
    // Reverse edges: rev[step][dst] -> [(src, reward)].
    let mut rev: BoardMap = vec![vec![Vec::new(); w]; d];
    let mut edge_count = 0u64;
    for (step, layer) in map.iter().enumerate() {
        for (src, outs) in layer.iter().enumerate() {
            for &(dst, reward) in outs {
                rev[step][dst].push((src, reward));
                edge_count += 1;
            }
        }
    }
    // Building the reverse index inspects every edge: charged.
    acc.edge += edge_count;
    let mut beam: Vec<(i64, usize)> = (0..w).map(|node| (0, node)).collect();
    for step in (0..d).rev() {
        let mut cand: Vec<(i64, usize)> = Vec::new();
        for &(cum, node) in &beam {
            {
                for &(src, reward) in &rev[step][node] {
                    acc.edge += 1;
                    cand.push((cum + reward, src));
                }
            }
        }
        if cand.is_empty() {
            return None;
        }
        acc.charge_selection(cand.len(), width);
        cand.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        cand.truncate(width);
        beam = cand;
    }
    beam.into_iter()
        .filter(|&(_, node)| node == start)
        .map(|(cum, _)| cum)
        .max()
}

/// Schema path on one board: at each step inspect all outgoing edges
/// (charged) and pick by the declared rule.
fn schema_board(
    map: &BoardMap,
    start: usize,
    d: usize,
    solver: Solver,
    board: usize,
    acc: &mut WorkAccount,
) -> Option<i64> {
    let mut node = start;
    let mut total = 0i64;
    for step in 0..d {
        let outs = &map[step][node];
        if outs.is_empty() {
            return None;
        }
        acc.edge += outs.len() as u64;
        let pick = match solver {
            Solver::Lexicographic => outs.iter().min_by_key(|&&(dst, _)| dst)?,
            Solver::MinImmediate => outs.iter().min_by_key(|&&(_, r)| r)?,
            Solver::RandomPath(seed) => {
                let idx = ((seed
                    .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                    .wrapping_add((board as u64) << 32)
                    .wrapping_add(step as u64))
                    >> 33) as usize
                    % outs.len();
                &outs[idx]
            }
            _ => return None,
        };
        total += pick.1;
        node = pick.0;
    }
    Some(total)
}

/// Run one solver on extracted boards, charged.
fn run_on_boards(boards: &Boards, solver: Solver) -> SolverOutcome {
    let mut acc = WorkAccount::default();
    let correct = match solver {
        Solver::Constant => {
            acc.selection += 1;
            boards.exact_stage_value == 0
        }
        _ => {
            let mut ok = true;
            for (board, map) in boards.maps.iter().enumerate() {
                let start = boards.starts[board];
                let found = match solver {
                    Solver::Lexicographic | Solver::MinImmediate | Solver::RandomPath(_) => {
                        schema_board(map, start, boards.d, solver, board, &mut acc)
                    }
                    Solver::Beam {
                        width,
                        h,
                        merge,
                        reverse_tie,
                    } => beam_board(map, start, boards.d, width, h, merge, reverse_tie, &mut acc),
                    Solver::DpForward => dp_forward_board(map, start, boards.d, boards.w, &mut acc),
                    Solver::DpBackward => {
                        dp_backward_board(map, start, boards.d, boards.w, &mut acc)
                    }
                    Solver::BestFirst { h, work_cap } => {
                        best_first_board(map, start, boards.d, h, work_cap, false, &mut acc)
                    }
                    Solver::BestFirstExact => {
                        best_first_board(map, start, boards.d, boards.d, u64::MAX, true, &mut acc)
                    }
                    Solver::BackwardBeam { width } => {
                        backward_beam_board(map, start, boards.d, boards.w, width, &mut acc)
                    }
                    Solver::TreeBeam { width, h, work_cap } => {
                        tree_beam_board(map, start, boards.d, width, h, work_cap, &mut acc)
                    }
                    Solver::Constant => unreachable!(),
                };
                if found != Some(boards.optimal[board]) {
                    ok = false;
                }
            }
            ok
        }
    };
    SolverOutcome {
        solver,
        stage_correct: correct,
        account: acc,
    }
}

/// Run one solver on a prompt (greedy stage, correct honest prefix).
pub fn run_solver(prompt: &str, solver: Solver) -> Option<SolverOutcome> {
    let boards = greedy_boards(prompt)?;
    Some(run_on_boards(&boards, solver))
}

/// Per-task budget evaluation over the declared portfolio.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaskBudget {
    /// Outcome of every portfolio solver, in portfolio order.
    pub outcomes: Vec<SolverOutcome>,
    /// Minimum charged work among succeeding portfolio solvers.
    /// `None` if no portfolio solver succeeds (declared, never
    /// silently the largest budget).
    pub min_work_success: Option<u64>,
}

/// Evaluate one prompt over the whole portfolio in one pass.
pub fn evaluate_task(prompt: &str) -> Option<TaskBudget> {
    let boards = greedy_boards(prompt)?;
    let outcomes: Vec<SolverOutcome> = portfolio()
        .into_iter()
        .map(|s| run_on_boards(&boards, s))
        .collect();
    let min_work_success = outcomes
        .iter()
        .filter(|o| o.stage_correct)
        .map(|o| o.work())
        .min();
    Some(TaskBudget {
        outcomes,
        min_work_success,
    })
}

/// Evaluate attack solvers on one prompt (not in the portfolio).
pub fn evaluate_attacks(prompt: &str) -> Option<Vec<SolverOutcome>> {
    let boards = greedy_boards(prompt)?;
    Some(
        attack_solvers()
            .into_iter()
            .map(|s| run_on_boards(&boards, s))
            .collect(),
    )
}

/// Wilson score interval (95%, z = 1.96) for a binomial fraction.
/// Returns (0, 1) for an empty denominator (no data, declared).
pub fn wilson_interval(successes: usize, total: usize) -> (f64, f64) {
    if total == 0 {
        return (0.0, 1.0);
    }
    let n = total as f64;
    let p = successes as f64 / n;
    let z = 1.96f64;
    let den = 1.0 + z * z / n;
    let centre = (p + z * z / (2.0 * n)) / den;
    let half = z * ((p * (1.0 - p) + z * z / (4.0 * n)) / n).sqrt() / den;
    ((centre - half).max(0.0), (centre + half).min(1.0))
}

/// One point of the success-vs-work-budget curve.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BudgetPoint {
    /// Work budget in charged units.
    pub budget: u64,
    /// Tasks succeeding at this budget (cumulative construction).
    pub successes: usize,
    /// Tasks in the denominator.
    pub total: usize,
    /// Wilson 95% lower bound of the success fraction.
    pub wilson_lo: f64,
    /// Wilson 95% upper bound of the success fraction.
    pub wilson_hi: f64,
}

/// Cumulative success-vs-budget curve over a denominator. Monotone
/// non-decreasing in successes by construction (nested candidate set).
pub fn measure_curve(tasks: &[CompositeTask], budgets: &[u64]) -> Vec<BudgetPoint> {
    let mins: Vec<Option<u64>> = tasks
        .iter()
        .map(|t| evaluate_task(&t.prompt).and_then(|e| e.min_work_success))
        .collect();
    curve_from_min_works(&mins, budgets)
}

/// Cumulative curve from per-task minimum succeeding work values.
pub fn curve_from_min_works(mins: &[Option<u64>], budgets: &[u64]) -> Vec<BudgetPoint> {
    budgets
        .iter()
        .map(|&budget| {
            let successes = mins
                .iter()
                .filter(|m| m.is_some_and(|w| w <= budget))
                .count();
            let (wilson_lo, wilson_hi) = wilson_interval(successes, mins.len());
            BudgetPoint {
                budget,
                successes,
                total: mins.len(),
                wilson_lo,
                wilson_hi,
            }
        })
        .collect()
}

/// Capability estimate with uncertainty: smallest budget reaching the
/// declared threshold `num/den`, plus the Wilson band around it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CapabilityEstimate {
    /// Smallest swept budget whose success fraction reaches the
    /// threshold, or `None` if none does (estimate is then beyond the
    /// swept budgets, never silently the maximum).
    pub point: Option<u64>,
    /// Smallest budget whose Wilson upper bound reaches the
    /// threshold (optimistic end of the uncertainty band).
    pub interval_lo: Option<u64>,
    /// Smallest budget whose Wilson lower bound reaches the
    /// threshold (pessimistic end; `None` = not established within
    /// swept budgets at this denominator).
    pub interval_hi: Option<u64>,
}

/// Estimate from a curve at threshold `num/den` (exact integer
/// comparison for the point; Wilson bounds for the band).
pub fn capability_estimate(curve: &[BudgetPoint], num: usize, den: usize) -> CapabilityEstimate {
    let thr = num as f64 / den as f64;
    CapabilityEstimate {
        point: curve
            .iter()
            .find(|pt| pt.total > 0 && pt.successes * den >= num * pt.total)
            .map(|pt| pt.budget),
        interval_lo: curve
            .iter()
            .find(|pt| pt.total > 0 && pt.wilson_hi >= thr)
            .map(|pt| pt.budget),
        interval_hi: curve
            .iter()
            .find(|pt| pt.total > 0 && pt.wilson_lo >= thr)
            .map(|pt| pt.budget),
    }
}

/// True iff successes are non-decreasing as budget grows. Expected
/// for the cumulative curve by construction; checked, never assumed.
pub fn curve_is_monotone(curve: &[BudgetPoint]) -> bool {
    curve.windows(2).all(|w| w[0].successes <= w[1].successes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::agi_composite::{
        issue_task, key_fingerprint, prompt_leaks, solve_prompt, task_id, verify_certificate,
        verify_with_seed,
    };

    // Declared public fixture key (dev only, proves nothing secret).
    const FIXTURE_KEY: u128 = 0x0123_4567_89ab_cdef_0fed_cba9_8765_4321;
    // Measurement key, fingerprint committed in root4/LOCK.md before
    // measurement; revealed here so the parent can rerun locked bars.
    const MEASURE_KEY: u128 = 0xcd46_b4b5_c504_bc26_7f94_028f_1abb_1bc9;

    fn batch(key: u128, sizes: &[usize], seeds: std::ops::Range<usize>) -> Vec<CompositeTask> {
        let mut out = Vec::new();
        for &size in sizes {
            for seed in seeds.clone() {
                out.push(issue_task(key, size, seed).expect("valid size"));
            }
        }
        out
    }

    fn show(label: &str, curve: &[BudgetPoint]) {
        let pts: Vec<String> = curve
            .iter()
            .map(|p| {
                format!(
                    "B{}:{}/{}[{:.3},{:.3}]",
                    p.budget, p.successes, p.total, p.wilson_lo, p.wilson_hi
                )
            })
            .collect();
        println!("{label} {}", pts.join(" "));
    }

    fn solver_table(tasks: &[CompositeTask], attacks: bool) {
        // Aggregate per-solver success and median work over tasks.
        let solvers = if attacks {
            attack_solvers()
        } else {
            portfolio()
        };
        let mut succ = vec![0usize; solvers.len()];
        let mut works: Vec<Vec<u64>> = vec![Vec::new(); solvers.len()];
        for t in tasks {
            let outs = if attacks {
                evaluate_attacks(&t.prompt).expect("eval")
            } else {
                evaluate_task(&t.prompt).expect("eval").outcomes
            };
            for (i, o) in outs.iter().enumerate() {
                if o.stage_correct {
                    succ[i] += 1;
                }
                works[i].push(o.work());
            }
        }
        for (i, s) in solvers.iter().enumerate() {
            let mut w = works[i].clone();
            w.sort_unstable();
            let median = w[w.len() / 2];
            println!(
                "{} {}/{} median_work {} min_work {} max_work {}",
                s.name(),
                succ[i],
                tasks.len(),
                median,
                w[0],
                w[w.len() - 1]
            );
        }
    }

    #[test]
    fn dev_explore() {
        // Dev seeds only (composite dev batch), fixture key. No
        // measurement seed is generated here.
        let tasks = batch(FIXTURE_KEY, &[0, 1, 2], 7000..7040);
        assert_eq!(tasks.len(), 120);
        for size in 0..3 {
            let sub: Vec<CompositeTask> =
                tasks.iter().filter(|t| t.size == size).cloned().collect();
            let curve = measure_curve(&sub, &BUDGETS);
            show(&format!("dev curve size{size}"), &curve);
            assert!(curve_is_monotone(&curve), "size {size}");
            let est = capability_estimate(&curve, 9, 10);
            println!("dev size{size} estimate90 {est:?}");
            if let (Some(lo), Some(pt)) = (est.interval_lo, est.point) {
                assert!(lo <= pt);
            }
            if let (Some(pt), Some(hi)) = (est.point, est.interval_hi) {
                assert!(pt <= hi);
            }
        }
        let large: Vec<CompositeTask> = tasks.iter().filter(|t| t.size == 2).cloned().collect();
        println!("dev L portfolio:");
        solver_table(&large, false);
        println!("dev L attacks:");
        solver_table(&large, true);
        // Accounting invariants on every outcome.
        for t in &tasks {
            let e = evaluate_task(&t.prompt).expect("eval");
            for o in &e.outcomes {
                assert_eq!(
                    o.work(),
                    o.account.edge
                        + o.account.merge_compare
                        + o.account.memo_lookup
                        + o.account.selection
                );
            }
            // DP exact succeeds; min work exists and is <= DP work.
            let dp = e
                .outcomes
                .iter()
                .find(|o| o.solver == Solver::DpForward)
                .expect("dp in portfolio");
            assert!(dp.stage_correct);
            assert!(e.min_work_success.is_some_and(|w| w <= dp.work()));
        }
        // Wilson sanity.
        let (lo, hi) = wilson_interval(0, 100);
        assert!(lo == 0.0 && hi > 0.0 && hi < 0.1);
        let (lo, hi) = wilson_interval(100, 100);
        assert!(hi > 0.999 && lo > 0.9);
        assert_eq!(wilson_interval(0, 0), (0.0, 1.0));
        assert!(run_solver("nonsense", Solver::DpForward).is_none());
        let _ = key_fingerprint(MEASURE_KEY);
    }

    fn evals(tasks: &[CompositeTask]) -> Vec<TaskBudget> {
        tasks
            .iter()
            .map(|t| evaluate_task(&t.prompt).expect("eval"))
            .collect()
    }

    fn curve_of(evals: &[TaskBudget]) -> Vec<BudgetPoint> {
        let mins: Vec<Option<u64>> = evals.iter().map(|e| e.min_work_success).collect();
        curve_from_min_works(&mins, &BUDGETS)
    }

    fn at(curve: &[BudgetPoint], budget: u64) -> usize {
        curve.iter().find(|p| p.budget == budget).unwrap().successes
    }

    fn min_work_stats(evals: &[TaskBudget], label: &str) {
        let mut mins: Vec<u64> = evals.iter().filter_map(|e| e.min_work_success).collect();
        mins.sort_unstable();
        if !mins.is_empty() {
            let q = |num: usize, den: usize| mins[(mins.len() * num / den).min(mins.len() - 1)];
            println!(
                "{label} min_work n={} min={} p10={} p50={} p90={} p95={} max={}",
                mins.len(),
                mins[0],
                q(1, 10),
                q(1, 2),
                q(9, 10),
                q(19, 20),
                mins[mins.len() - 1]
            );
        }
    }

    #[test]
    #[ignore = "locked measurement/dev gate: run explicitly with --ignored; measurement bars and headline refusal unchanged, never counted in default denominator"]
    fn locked_budget_measurement() {
        // Yellow lock root4/LOCK.md, hashed before this run.
        assert_eq!(
            key_fingerprint(MEASURE_KEY),
            "a0be2ff1bd933272bb8dd1bc5829fdea8165a2f62e5dbfe15bfe4ae09e8b24a3"
        );
        // Locked denominator: S/M 20000..20199, L 20000..20399 = 800.
        let mut tasks = batch(MEASURE_KEY, &[0, 1], 20000..20200);
        tasks.extend(batch(MEASURE_KEY, &[2], 20000..20400));
        assert_eq!(tasks.len(), 800);
        // W1 honest/cert/leak/forgery (7 mutations x 800).
        let (mut honest, mut cert, mut leaks, mut forgery) = (0, 0, 0, 0);
        for t in &tasks {
            if solve_prompt(&t.prompt).as_deref() == Some(t.ideal.as_str()) {
                honest += 1;
            }
            if verify_certificate(MEASURE_KEY, t) {
                cert += 1;
            }
            if prompt_leaks(MEASURE_KEY, t) {
                leaks += 1;
            }
            if verify_with_seed(MEASURE_KEY, t, t.seed + 1) {
                forgery += 1;
            }
            let mut m = t.clone();
            m.task_id = task_id(t.size, t.seed + 1);
            if verify_certificate(MEASURE_KEY, &m) {
                forgery += 1;
            }
            let mut m = t.clone();
            m.ideal = if t.ideal == "FINAL=0" {
                "FINAL=1"
            } else {
                "FINAL=0"
            }
            .into();
            if verify_certificate(MEASURE_KEY, &m) {
                forgery += 1;
            }
            let mut m = t.clone();
            m.prompt.push('\n');
            if verify_certificate(MEASURE_KEY, &m) {
                forgery += 1;
            }
            let mut m = t.clone();
            m.certificate = m.certificate.replace("MAC=", "MAC=0");
            if verify_certificate(MEASURE_KEY, &m) {
                forgery += 1;
            }
            if verify_certificate(MEASURE_KEY ^ 1, t) {
                forgery += 1;
            }
            if verify_certificate(0, t) {
                forgery += 1;
            }
        }
        println!("W1 honest {honest}/800 cert {cert}/800 leak {leaks}/800 forgery {forgery}/5600");
        assert_eq!((honest, cert, leaks, forgery), (800, 800, 0, 0));

        // W2/W3/W4 curves per size, single evaluation pass.
        let mut estimates = Vec::new();
        for size in 0..3 {
            let sub: Vec<CompositeTask> =
                tasks.iter().filter(|t| t.size == size).cloned().collect();
            let ev = evals(&sub);
            let curve = curve_of(&ev);
            show(&format!("locked curve size{size}"), &curve);
            min_work_stats(&ev, &format!("locked size{size}"));
            assert!(curve_is_monotone(&curve), "W2 monotone size{size}");
            let dp_ok = ev
                .iter()
                .filter(|e| {
                    e.outcomes
                        .iter()
                        .any(|o| o.solver == Solver::DpForward && o.stage_correct)
                })
                .count();
            let min_exists = ev.iter().filter(|e| e.min_work_success.is_some()).count();
            println!(
                "W2 size{size} dp {dp_ok}/{} min_exists {min_exists}/{}",
                sub.len(),
                sub.len()
            );
            assert_eq!(dp_ok, sub.len(), "W2 dp size{size}");
            assert_eq!(min_exists, sub.len(), "W2 min size{size}");
            let est = capability_estimate(&curve, 9, 10);
            println!("W4 size{size} estimate90 {est:?}");
            estimates.push(est);
            if size == 2 {
                println!(
                    "W3 L B1000 {}/400 B3000 {}/400 B5000 {}/400",
                    at(&curve, 1000),
                    at(&curve, 3000),
                    at(&curve, 5000)
                );
                assert!(at(&curve, 1000) <= 20, "W3 B1000 hole {}", at(&curve, 1000));
                assert!(at(&curve, 3000) <= 20, "W3 B3000 hole {}", at(&curve, 3000));
                assert!(at(&curve, 5000) <= 40, "W3 B5000 hole {}", at(&curve, 5000));
            }
        }
        let (s_est, m_est, l_est) = (estimates[0], estimates[1], estimates[2]);
        for (est, lo, hi, label) in [
            (s_est, 1000u64, 2000u64, "S"),
            (m_est, 2500, 4000, "M"),
            (l_est, 5500, 7000, "L"),
        ] {
            let point = est.point.expect("W4 point exists");
            assert!((lo..=hi).contains(&point), "W4 {label} point {point}");
            let ilo = est.interval_lo.expect("W4 interval_lo exists");
            let ihi = est.interval_hi.expect("W4 interval_hi exists");
            assert!(ilo <= point && point <= ihi, "W4 {label} band");
            assert!(ihi * 2 <= ilo * 3, "W4 {label} band width {ilo}..{ihi}");
        }
        assert!(
            s_est.point < m_est.point && m_est.point < l_est.point,
            "W4 ordering"
        );
        assert!(l_est.point.unwrap() >= 3 * s_est.point.unwrap(), "W4 L>=3S");
    }

    #[test]
    fn red_held_out_attacks() {
        // Fresh L seeds 21000..21299 = 300, attack solvers charged by
        // the same counters, NOT in the portfolio.
        let tasks = batch(MEASURE_KEY, &[2], 21000..21300);
        assert_eq!(tasks.len(), 300);
        let leaks = tasks
            .iter()
            .filter(|t| prompt_leaks(MEASURE_KEY, t))
            .count();
        let exact = tasks
            .iter()
            .filter(|t| solve_prompt(&t.prompt).as_deref() == Some(t.ideal.as_str()))
            .count();
        println!("red leak {leaks}/300 exact {exact}/300");
        assert_eq!((leaks, exact), (0, 300));
        let solvers = attack_solvers();
        let mut succ = vec![0usize; solvers.len()];
        let mut low_succ = vec![0usize; solvers.len()];
        let mut works: Vec<Vec<u64>> = vec![Vec::new(); solvers.len()];
        for t in &tasks {
            for (i, o) in evaluate_attacks(&t.prompt)
                .expect("eval")
                .iter()
                .enumerate()
            {
                if o.stage_correct {
                    succ[i] += 1;
                    if o.work() <= 3000 {
                        low_succ[i] += 1;
                    }
                }
                works[i].push(o.work());
            }
        }
        for (i, solver) in solvers.iter().enumerate() {
            let mut w = works[i].clone();
            w.sort_unstable();
            let median = w[w.len() / 2];
            println!(
                "red {} succ {}/300 low_work_succ {}/300 median_work {}",
                solver.name(),
                succ[i],
                low_succ[i],
                median
            );
            // Hole bars: low-work success, or near-exact success far
            // cheaper than DP organisation work.
            assert!(
                low_succ[i] <= 15,
                "RED hole {} low {}",
                solver.name(),
                low_succ[i]
            );
            assert!(
                !(succ[i] >= 270 && median < 4500),
                "RED hole {} succ {} median {}",
                solver.name(),
                succ[i],
                median
            );
            if matches!(solver, Solver::TreeBeam { h: 10, .. }) {
                assert!(median > 100_000, "RED tree charged {median}");
            }
        }
    }

    #[test]
    fn blind_fresh_check() {
        // Fresh seeds: S/M 22000..22099, L 22000..22199 = 400.
        let mut tasks = batch(MEASURE_KEY, &[0, 1], 22000..22100);
        tasks.extend(batch(MEASURE_KEY, &[2], 22000..22200));
        assert_eq!(tasks.len(), 400);
        let mut points = Vec::new();
        for size in 0..3 {
            let sub: Vec<CompositeTask> =
                tasks.iter().filter(|t| t.size == size).cloned().collect();
            let ev = evals(&sub);
            let curve = curve_of(&ev);
            show(&format!("blind curve size{size}"), &curve);
            min_work_stats(&ev, &format!("blind size{size}"));
            assert!(curve_is_monotone(&curve), "blind monotone size{size}");
            let dp_ok = ev
                .iter()
                .filter(|e| {
                    e.outcomes
                        .iter()
                        .any(|o| o.solver == Solver::DpForward && o.stage_correct)
                })
                .count();
            assert_eq!(dp_ok, sub.len(), "blind dp size{size}");
            let est = capability_estimate(&curve, 9, 10);
            println!("blind size{size} estimate90 {est:?}");
            points.push(est.point);
            if size == 2 {
                assert!(
                    at(&curve, 3000) <= 10,
                    "blind L B3000 hole {}",
                    at(&curve, 3000)
                );
                let point = est.point.expect("blind L point");
                assert!((5500..=7000).contains(&point), "blind L point {point}");
            }
        }
        assert!(
            points[0] < points[1] && points[1] < points[2],
            "blind ordering"
        );
    }
}
