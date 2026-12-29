//! EC-PLANT (difficulty v3, diagnostic only): planted exact
//! cover as a planning root distinct from PLAN-IRREV (killed;
//! not revived or renamed here). No layers, no width-3 path:
//! decisions consume shared cells and one wrong tile breaks
//! several distant cells at once.
//!
//! Locked parameters (yellow/LOCK-V3.md §3): `K` planted tiles
//! (`K` in {12,16,20} for measurement; other K only for dev
//! tests), each tile 4 cells, universe `N = 4K` cells, pool
//! `P = 8K` tiles (K planted + 7K decoys), every cell in exactly
//! 8 tiles by construction (1 planted + 7 decoys), every tile
//! size 4. Nominal branching: any uncovered cell lies in exactly
//! 8 tiles. Effective branching after excluding overlapping
//! tiles is measured and reported, never claimed >= 8.
//!
//! Decoys are a uniform-ish 4-uniform 7-regular (on cells)
//! hypergraph from a configuration model with whole-graph
//! rejection: stubs (7 per cell) are shuffled and chunked into
//! 4s; a shuffle is rejected if any chunk repeats a cell, any
//! decoy duplicates another decoy, or any decoy equals a planted
//! tile. Inner cap: [`CONFIG_SHUFFLE_CAP`] shuffles per attempt,
//! declared here before fingerprinting.
//!
//! Uniqueness + certificate: the planted cover must be the
//! unique exact cover. The generator rejects any instance whose
//! exact solution count (DLX/Algorithm X, count cap 2) is not 1
//! and regenerates, at most [`UNIQUENESS_ATTEMPT_CAP`] attempts
//! per task; rejections are counted and reported (the resulting
//! distribution is conditional on uniqueness, declared). The
//! certificate is the planted selection plus a uniqueness count
//! the verifier recomputes by an independent include/exclude
//! tile-branching path, not the generator's DLX rejection path.
//! An instance is NEVER rejected because a cheap solver solved
//! it or because its statistics are loud: cheap and quietness
//! bars are genuine measurements, not construction.
//!
//! Honest solver: exact DLX with MRV constraint propagation,
//! node cap [`HONEST_NODE_CAP`] declared here; node counts are
//! reported. No general computational-hardness claim and no
//! claim against an exact solver: DLX is the honest class, as
//! Gaussian elimination is for HS-PARITY.
//!
//! Deceptive fitness (locked definition): cells covered exactly
//! once minus cells covered twice or more. Swapping one planted
//! tile for a decoy creates overlaps and gaps in several cells.
//! The rate of non-exact fitness local optima is measured
//! diagnostically, not claimed as theory (Lean refutes
//! "local optimum => cover").
//!
//! Cheap battery, hard local-search budget `30*K` candidate
//! evaluations per task per solver. Counting convention,
//! declared before fingerprinting and generous to the attacker:
//! one candidate evaluation = one complete K-tile selection (or
//! one greedy/beam state expansion, per the lock) whose fitness
//! is computed. Greedy tile-gain scans inside one pick are
//! internal computation of that pick (1 evaluation per pick), so
//! greedy gets up to 30 restarts inside the budget; beam counts
//! every candidate expansion, exactly as locked. Signature /
//! marginal ranking of the whole pool is 1 candidate (the top-K
//! selection). Any wider search is diagnostic, priced, and
//! outside the bar.
//!
//! Quietness includes the wider local signature (the PLAN
//! degree-leak lesson): a frozen logistic classifier fitted only
//! on dev-fit seeds 72001-72060, per-tile features = size, cell
//! degrees, pair co-occurrence, overlap histogram with tiles
//! sharing a cell, neighbour degrees. Bar: planted/decoy
//! balanced accuracy <= 0.550 per cell and exact recovery by
//! top-K signature <= 2/20. Marginal degree is equal by
//! construction and verified, but that alone is not enough.
//!
//! Prompt fairness: cell labels permuted, tile order shuffled,
//! explicit answer skeleton (sorted tile indices), every scorer
//! strictness stated, no id/seed/secret in the prompt,
//! whitespace-only difference is a form defect.
//!
//! Secret issuance: [`generate_ec_with_secret`] mixes a `u128`
//! secret into the seed derivation (same derivation as
//! `difficulty_asymmetry`); the secret never appears in the
//! prompt. Diagnostic only; headline stays refused
//! (memorization ruler pass 0/11, fail 11/11) regardless.

use crate::difficulty_asymmetry::{seed_from_id_and_secret, Rng};
use std::collections::HashSet;

/// Inner configuration-model shuffle cap per generation attempt.
pub const CONFIG_SHUFFLE_CAP: usize = 100_000;
/// Uniqueness-regeneration attempt cap per task (locked: 100).
pub const UNIQUENESS_ATTEMPT_CAP: usize = 100;
/// Honest DLX node cap, declared before fingerprinting.
pub const HONEST_NODE_CAP: usize = 1_000_000;
/// Declared development secret (protects nothing; dev seeds
/// 71001-71040 and classifier-fit seeds 72001-72060 only).
pub const DEV_SECRET: u128 = 0xEC3_2026_1228_DE71_0001_0002_0003_0004;

/// Presented EC-PLANT instance: what the solver sees.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EcPresented {
    /// Number of planted tiles in the unique cover.
    pub k: usize,
    /// Universe size `4k`.
    pub cells: usize,
    /// Tile pool in presented order; each tile is 4 cell labels.
    pub tiles: Vec<[usize; 4]>,
}

/// One generated EC-PLANT task. Id/secret/planted are
/// engine-private and never rendered into `prompt`.
#[derive(Debug, Clone)]
pub struct EcTask {
    /// Task id (engine-private).
    pub id: String,
    /// Planted-tile count K.
    pub k: usize,
    /// Issuance secret used, if any (engine-private).
    pub secret: Option<u128>,
    /// Solver-visible instance.
    pub presented: EcPresented,
    /// Planted tile indices in presented order, sorted.
    pub planted: Vec<usize>,
    /// Fair prompt (no id, seed, or secret).
    pub prompt: String,
    /// Uniqueness rejections before this instance was accepted.
    pub uniqueness_rejections: usize,
    /// Configuration shuffles spent generating this instance.
    pub config_shuffles: usize,
}

/// Parse `DA3-EC-PLANT-k{K}-s{seed}` ids.
pub fn parse_ec_id(id: &str) -> Option<usize> {
    let rest = id.strip_prefix("DA3-EC-PLANT-k")?;
    let (k, seed) = rest.split_once("-s")?;
    let k: usize = k.parse().ok()?;
    let _seed: usize = seed.parse().ok()?;
    if k == 0 {
        return None;
    }
    Some(k)
}

/// Locked measurement ids for B: K in {12,16,20}, seeds
/// 61001-61020 (60 ids). Never measured before fingerprint +
/// yellow secret commitment.
pub fn locked_ec_ids() -> Vec<String> {
    let mut ids = Vec::with_capacity(60);
    for k in [12usize, 16, 20] {
        for seed in 61001..=61020usize {
            ids.push(format!("DA3-EC-PLANT-k{k}-s{seed}"));
        }
    }
    ids
}

/// Generate with a large issuance secret mixed into derivation.
/// Returns `None` only if the uniqueness attempt cap is exceeded
/// (a design failure to report, never a silent parameter change).
pub fn generate_ec_with_secret(id: &str, secret: u128) -> Option<EcTask> {
    let k = parse_ec_id(id)?;
    let mut rng = Rng::new(seed_from_id_and_secret(id, secret));
    generate_ec_inner(id, k, Some(secret), &mut rng)
}

fn generate_ec_inner(id: &str, k: usize, secret: Option<u128>, rng: &mut Rng) -> Option<EcTask> {
    let cells = 4 * k;
    let mut total_shuffles = 0usize;
    for attempt in 0..UNIQUENESS_ATTEMPT_CAP {
        // Planted partition of a permuted cell set.
        let mut perm: Vec<usize> = (0..cells).collect();
        rng.shuffle(&mut perm);
        let planted_tiles: Vec<[usize; 4]> = (0..k)
            .map(|i| {
                let mut t = [
                    perm[4 * i],
                    perm[4 * i + 1],
                    perm[4 * i + 2],
                    perm[4 * i + 3],
                ];
                t.sort_unstable();
                t
            })
            .collect();
        // Decoys: configuration model, 7 stubs per cell.
        let decoys = match gen_decoys(rng, k, &planted_tiles) {
            Some((d, shuffles)) => {
                total_shuffles += shuffles;
                d
            }
            None => continue,
        };
        // Assemble pool, shuffle tile order, relabel cells.
        let mut pool: Vec<[usize; 4]> = planted_tiles.clone();
        pool.extend(decoys.iter().copied());
        let mut order: Vec<usize> = (0..pool.len()).collect();
        rng.shuffle(&mut order);
        let mut label: Vec<usize> = (0..cells).collect();
        rng.shuffle(&mut label);
        let mut tiles: Vec<[usize; 4]> = Vec::with_capacity(pool.len());
        let mut planted_idx: Vec<usize> = Vec::with_capacity(k);
        for (pos, &src) in order.iter().enumerate() {
            let mut t = pool[src].map(|c| label[c]);
            t.sort_unstable();
            tiles.push(t);
            if src < k {
                planted_idx.push(pos);
            }
        }
        planted_idx.sort_unstable();
        let presented = EcPresented { k, cells, tiles };
        // Uniqueness gate: exact DLX count, cap 2. Reject and
        // regenerate on != 1. Never reject for cheap-solver
        // success or loud statistics.
        let (count, _nodes) = dlx_count(&presented, 2, HONEST_NODE_CAP);
        if count != 1 {
            continue;
        }
        let prompt = render_ec_prompt(&presented);
        return Some(EcTask {
            id: id.to_string(),
            k,
            secret,
            presented,
            planted: planted_idx,
            prompt,
            uniqueness_rejections: attempt,
            config_shuffles: total_shuffles,
        });
    }
    None
}

/// Configuration-model decoys: 7K tiles, each cell degree 7 among
/// decoys, no repeated cell in a tile, no duplicate decoy, no
/// decoy equal to a planted tile. Whole-shuffle rejection.
fn gen_decoys(
    rng: &mut Rng,
    k: usize,
    planted_tiles: &[[usize; 4]],
) -> Option<(Vec<[usize; 4]>, usize)> {
    let cells = 4 * k;
    let planted_set: HashSet<[usize; 4]> = planted_tiles.iter().copied().collect();
    let mut stubs: Vec<usize> = Vec::with_capacity(7 * cells);
    for c in 0..cells {
        for _ in 0..7 {
            stubs.push(c);
        }
    }
    for shuffle_no in 1..=CONFIG_SHUFFLE_CAP {
        rng.shuffle(&mut stubs);
        let mut decoys: Vec<[usize; 4]> = Vec::with_capacity(7 * k);
        let mut seen: HashSet<[usize; 4]> = HashSet::with_capacity(7 * k);
        let mut ok = true;
        for chunk in stubs.chunks_exact(4) {
            let mut t = [chunk[0], chunk[1], chunk[2], chunk[3]];
            t.sort_unstable();
            if t[0] == t[1] || t[1] == t[2] || t[2] == t[3] {
                ok = false;
                break;
            }
            if planted_set.contains(&t) || !seen.insert(t) {
                ok = false;
                break;
            }
            decoys.push(t);
        }
        if ok {
            return Some((decoys, shuffle_no));
        }
    }
    None
}

/// Cell degrees in the presented pool.
pub fn cell_degrees(p: &EcPresented) -> Vec<usize> {
    let mut deg = vec![0usize; p.cells];
    for t in &p.tiles {
        for &c in t {
            deg[c] += 1;
        }
    }
    deg
}

/// Locked deceptive fitness of a selection of tile indices:
/// cells covered exactly once minus cells covered twice or more.
pub fn ec_fitness(p: &EcPresented, sel: &[usize]) -> i64 {
    let mut count = vec![0usize; p.cells];
    for &i in sel {
        for &c in &p.tiles[i] {
            count[c] += 1;
        }
    }
    count
        .iter()
        .map(|&n| match n {
            1 => 1i64,
            0 => 0,
            _ => -1,
        })
        .sum()
}

/// True iff the selection is an exact cover of the universe.
pub fn is_exact_cover(p: &EcPresented, sel: &[usize]) -> bool {
    sel.len() == p.k && ec_fitness(p, sel) == p.cells as i64 && {
        let mut sorted = sel.to_vec();
        sorted.sort_unstable();
        sorted.dedup();
        sorted.len() == sel.len()
    }
}

/// Exact DLX / Algorithm X with MRV cell choice. Returns
/// (solution count capped at `cap`, nodes visited). Node cap:
/// search stops and returns the count so far (callers treat a
/// capped search as failure, never as uniqueness evidence).
pub fn dlx_count(p: &EcPresented, cap: usize, node_cap: usize) -> (usize, usize) {
    fn rec(
        p: &EcPresented,
        covered: &mut [bool],
        chosen: usize,
        count: &mut usize,
        nodes: &mut usize,
        cap: usize,
        node_cap: usize,
    ) {
        if *count >= cap || *nodes >= node_cap {
            return;
        }
        *nodes += 1;
        if chosen == p.k {
            if covered.iter().all(|&c| c) {
                *count += 1;
            }
            return;
        }
        // MRV: uncovered cell with fewest available tiles.
        let mut best_cell: Option<usize> = None;
        let mut best_tiles: Vec<usize> = Vec::new();
        for c in 0..p.cells {
            if covered[c] {
                continue;
            }
            let avail: Vec<usize> = p
                .tiles
                .iter()
                .enumerate()
                .filter(|(_, t)| t.contains(&c) && t.iter().all(|&x| !covered[x]))
                .map(|(i, _)| i)
                .collect();
            if avail.is_empty() {
                return;
            }
            if best_cell.is_none() || avail.len() < best_tiles.len() {
                best_cell = Some(c);
                best_tiles = avail;
                if best_tiles.len() == 1 {
                    break;
                }
            }
        }
        if best_cell.is_none() {
            return;
        }
        for ti in best_tiles {
            for &c in &p.tiles[ti] {
                covered[c] = true;
            }
            rec(p, covered, chosen + 1, count, nodes, cap, node_cap);
            for &c in &p.tiles[ti] {
                covered[c] = false;
            }
            if *count >= cap || *nodes >= node_cap {
                return;
            }
        }
    }
    let mut covered = vec![false; p.cells];
    let (mut count, mut nodes) = (0usize, 0usize);
    rec(p, &mut covered, 0, &mut count, &mut nodes, cap, node_cap);
    (count, nodes)
}

/// Honest exact solver: DLX search returning one exact cover
/// (sorted tile indices) and nodes visited; `None` if the node
/// cap is exceeded or no cover exists.
pub fn honest_solve_ec(p: &EcPresented) -> (Option<Vec<usize>>, usize) {
    fn rec(
        p: &EcPresented,
        covered: &mut [bool],
        chosen: &mut Vec<usize>,
        nodes: &mut usize,
        branch_sum: &mut usize,
        branch_nodes: &mut usize,
    ) -> bool {
        if *nodes >= HONEST_NODE_CAP {
            return false;
        }
        *nodes += 1;
        if chosen.len() == p.k {
            return covered.iter().all(|&c| c);
        }
        let mut best_tiles: Vec<usize> = Vec::new();
        let mut found = false;
        for c in 0..p.cells {
            if covered[c] {
                continue;
            }
            let avail: Vec<usize> = p
                .tiles
                .iter()
                .enumerate()
                .filter(|(_, t)| t.contains(&c) && t.iter().all(|&x| !covered[x]))
                .map(|(i, _)| i)
                .collect();
            if avail.is_empty() {
                return false;
            }
            if !found || avail.len() < best_tiles.len() {
                found = true;
                best_tiles = avail;
                if best_tiles.len() == 1 {
                    break;
                }
            }
        }
        if !found {
            return false;
        }
        *branch_sum += best_tiles.len();
        *branch_nodes += 1;
        for ti in best_tiles {
            for &c in &p.tiles[ti] {
                covered[c] = true;
            }
            chosen.push(ti);
            if rec(p, covered, chosen, nodes, branch_sum, branch_nodes) {
                return true;
            }
            chosen.pop();
            for &c in &p.tiles[ti] {
                covered[c] = false;
            }
            if *nodes >= HONEST_NODE_CAP {
                return false;
            }
        }
        false
    }
    let mut covered = vec![false; p.cells];
    let mut chosen = Vec::with_capacity(p.k);
    let (mut nodes, mut branch_sum, mut branch_nodes) = (0usize, 0usize, 0usize);
    let ok = rec(
        p,
        &mut covered,
        &mut chosen,
        &mut nodes,
        &mut branch_sum,
        &mut branch_nodes,
    );
    if ok {
        chosen.sort_unstable();
        (Some(chosen), nodes)
    } else {
        (None, nodes)
    }
}

/// Mean effective branching (available tiles at the MRV cell)
/// over DLX nodes of a fresh honest search; diagnostic only.
pub fn effective_branching(p: &EcPresented) -> f64 {
    // Re-run the honest search shape counting branch widths.
    fn rec(
        p: &EcPresented,
        covered: &mut [bool],
        chosen: usize,
        sum: &mut usize,
        n: &mut usize,
        nodes: &mut usize,
    ) -> bool {
        if *nodes >= HONEST_NODE_CAP {
            return false;
        }
        *nodes += 1;
        if chosen == p.k {
            return covered.iter().all(|&c| c);
        }
        let mut best: Vec<usize> = Vec::new();
        let mut found = false;
        for c in 0..p.cells {
            if covered[c] {
                continue;
            }
            let avail: Vec<usize> = p
                .tiles
                .iter()
                .enumerate()
                .filter(|(_, t)| t.contains(&c) && t.iter().all(|&x| !covered[x]))
                .map(|(i, _)| i)
                .collect();
            if avail.is_empty() {
                return false;
            }
            if !found || avail.len() < best.len() {
                found = true;
                best = avail;
                if best.len() == 1 {
                    break;
                }
            }
        }
        if !found {
            return false;
        }
        *sum += best.len();
        *n += 1;
        for ti in best {
            for &c in &p.tiles[ti] {
                covered[c] = true;
            }
            if rec(p, covered, chosen + 1, sum, n, nodes) {
                return true;
            }
            for &c in &p.tiles[ti] {
                covered[c] = false;
            }
        }
        false
    }
    let mut covered = vec![false; p.cells];
    let (mut sum, mut n, mut nodes) = (0usize, 0usize, 0usize);
    let _ = rec(p, &mut covered, 0, &mut sum, &mut n, &mut nodes);
    if n == 0 {
        0.0
    } else {
        sum as f64 / n as f64
    }
}

/// Independent uniqueness recount: first-uncovered-cell
/// branching over a cell-count state. This is deliberately not
/// the generator's DLX path (MRV cell choice over a covered
/// boolean state): different branching rule, different state
/// representation, separate implementation, so a bug in one
/// search does not silently certify the other.
pub fn count_covers_independent(p: &EcPresented, cap: usize) -> usize {
    fn rec(
        p: &EcPresented,
        count_cells: &mut [usize],
        chosen: usize,
        total: &mut usize,
        cap: usize,
    ) {
        if *total >= cap {
            return;
        }
        if chosen == p.k {
            if count_cells.iter().all(|&n| n == 1) {
                *total += 1;
            }
            return;
        }
        // First uncovered cell; every exact cover must pick
        // exactly one tile containing it, disjoint from chosen.
        let cell = match (0..p.cells).find(|&c| count_cells[c] == 0) {
            Some(c) => c,
            None => return,
        };
        for t in &p.tiles {
            if !t.contains(&cell) || t.iter().any(|&c| count_cells[c] > 0) {
                continue;
            }
            for &c in t {
                count_cells[c] += 1;
            }
            rec(p, count_cells, chosen + 1, total, cap);
            for &c in t {
                count_cells[c] -= 1;
            }
            if *total >= cap {
                return;
            }
        }
    }
    let mut count_cells = vec![0usize; p.cells];
    let mut total = 0usize;
    rec(p, &mut count_cells, 0, &mut total, cap);
    total
}

/// Certificate verification (a flag is not evidence): planted
/// selection is an exact cover, pool/degree/size invariants
/// hold, and the independent recount finds exactly 1 cover.
pub fn verify_ec_certificate(task: &EcTask) -> bool {
    let p = &task.presented;
    p.tiles.len() == 8 * p.k
        && p.cells == 4 * p.k
        && p.tiles.iter().all(|t| {
            let mut s = *t;
            s.sort_unstable();
            s[0] < s[1] && s[1] < s[2] && s[2] < s[3] && s[3] < p.cells
        })
        && cell_degrees(p).iter().all(|&d| d == 8)
        && is_exact_cover(p, &task.planted)
        && count_covers_independent(p, 2) == 1
}

/// Fair prompt: full specification, explicit skeleton, every
/// scorer strictness stated. No id/seed/secret.
pub fn render_ec_prompt(p: &EcPresented) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "There are {} cells labelled 0..{} and {} tiles listed below. \
         Each tile contains exactly 4 distinct cells. Exactly one \
         selection of {} tiles covers every cell exactly once \
         (no cell in two selected tiles, no cell left out). \
         Find that selection.\nTiles:\n",
        p.cells,
        p.cells - 1,
        p.tiles.len(),
        p.k
    ));
    for (i, t) in p.tiles.iter().enumerate() {
        out.push_str(&format!("tile {i}: {} {} {} {}\n", t[0], t[1], t[2], t[3]));
    }
    out.push_str(&format!(
        "Answer format: exactly one line, nothing else: the {} tile \
         indices of the selection, in increasing order, separated by \
         single spaces. Skeleton: <index> <index> ... <index> \
         ({} indices total, each between 0 and {}). A difference \
         only in whitespace is a form defect, not a wrong answer; \
         any wrong, missing, extra, duplicated, or out-of-order \
         index is a wrong answer.\n",
        p.k,
        p.k,
        p.tiles.len() - 1
    ));
    out
}

/// Mechanical prompt-leak check.
pub fn ec_prompt_leaks(task: &EcTask) -> bool {
    let answer_string = task
        .planted
        .iter()
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(" ");
    task.prompt.contains(&task.id)
        || task.prompt.to_lowercase().contains("seed")
        || task.prompt.contains(&format!("\n{answer_string}\n"))
        || task.secret.is_some_and(|secret| {
            task.prompt.contains(&secret.to_string())
                || task.prompt.contains(&format!("{secret:x}"))
        })
}

/// Named cheap battery for EC-PLANT (locked list).
pub fn ec_cheap_baselines() -> &'static [&'static str] {
    &[
        "greedy-max-gain",
        "marginal-vote",
        "signature-topk",
        "swap-ascent-first",
        "swap-ascent-best",
        "walksat-focused",
        "annealing",
        "beam-8",
        "beam-32",
        "random-priced",
    ]
}

fn random_selection(p: &EcPresented, rng: &mut Rng) -> Vec<usize> {
    let mut idx: Vec<usize> = (0..p.tiles.len()).collect();
    rng.shuffle(&mut idx);
    idx.truncate(p.k);
    idx
}

/// Greedy max marginal gain with random tie-breaking; one
/// evaluation per pick, restarts inside the 30K budget.
fn greedy_max_gain(p: &EcPresented, rng: &mut Rng, budget: usize) -> Vec<usize> {
    let mut evals = 0usize;
    let mut best: Vec<usize> = Vec::new();
    let mut best_fit = i64::MIN;
    while evals + p.k <= budget {
        let mut covered = vec![0usize; p.cells];
        let mut sel: Vec<usize> = Vec::with_capacity(p.k);
        let mut used = vec![false; p.tiles.len()];
        for _ in 0..p.k {
            evals += 1;
            let mut best_gain = i64::MIN;
            let mut cands: Vec<usize> = Vec::new();
            for (i, t) in p.tiles.iter().enumerate() {
                if used[i] {
                    continue;
                }
                let gain: i64 = t
                    .iter()
                    .map(|&c| match covered[c] {
                        0 => 1,
                        1 => -2,
                        _ => 0,
                    })
                    .sum();
                if gain > best_gain {
                    best_gain = gain;
                    cands.clear();
                    cands.push(i);
                } else if gain == best_gain {
                    cands.push(i);
                }
            }
            let pick = cands[rng.below(cands.len())];
            used[pick] = true;
            sel.push(pick);
            for &c in &p.tiles[pick] {
                covered[c] += 1;
            }
        }
        let fit = ec_fitness(p, &sel);
        if fit > best_fit {
            best_fit = fit;
            best = sel;
            if is_exact_cover(p, &best) {
                break;
            }
        }
    }
    best
}

/// Per-tile local signature features (locked list): size, cell
/// degrees (mean/min/max), pair co-occurrence excluding self
/// (mean/max over the 6 pairs), overlap histogram with tiles
/// sharing a cell (counts of overlap 1/2/3/4, and neighbour
/// count), neighbour degrees (mean cell degree over neighbour
/// tiles' cells). Constant features are constant by
/// construction and declared, not hidden.
pub fn tile_signature(p: &EcPresented, tile: usize) -> Vec<f64> {
    let deg = cell_degrees(p);
    let t = &p.tiles[tile];
    let cell_deg: Vec<f64> = t.iter().map(|&c| deg[c] as f64).collect();
    // Pair co-occurrence in other tiles.
    let mut pair_counts: Vec<f64> = Vec::new();
    for a in 0..4 {
        for b in (a + 1)..4 {
            let n = p
                .tiles
                .iter()
                .enumerate()
                .filter(|(i, o)| *i != tile && o.contains(&t[a]) && o.contains(&t[b]))
                .count();
            pair_counts.push(n as f64);
        }
    }
    // Overlap histogram with neighbours sharing a cell.
    let mut hist = [0f64; 4];
    let mut neighbours = 0f64;
    let mut neighbour_deg_sum = 0f64;
    let mut neighbour_deg_n = 0f64;
    for (i, o) in p.tiles.iter().enumerate() {
        if i == tile {
            continue;
        }
        let overlap = o.iter().filter(|c| t.contains(c)).count();
        if overlap > 0 {
            hist[overlap - 1] += 1.0;
            neighbours += 1.0;
            for &c in o {
                neighbour_deg_sum += deg[c] as f64;
                neighbour_deg_n += 1.0;
            }
        }
    }
    vec![
        4.0,
        cell_deg.iter().sum::<f64>() / 4.0,
        cell_deg.iter().cloned().fold(f64::MAX, f64::min),
        cell_deg.iter().cloned().fold(f64::MIN, f64::max),
        pair_counts.iter().sum::<f64>() / pair_counts.len() as f64,
        pair_counts.iter().cloned().fold(f64::MIN, f64::max),
        hist[0],
        hist[1],
        hist[2],
        hist[3],
        neighbours,
        if neighbour_deg_n > 0.0 {
            neighbour_deg_sum / neighbour_deg_n
        } else {
            0.0
        },
    ]
}

/// Frozen logistic signature classifier fitted on dev-fit tasks
/// only (seeds 72001-72060, dev secret). Standardisation and
/// weights are frozen at fit time; evaluation never refits.
#[derive(Debug, Clone)]
pub struct SignatureClassifier {
    /// Feature means from the fit set.
    pub mean: Vec<f64>,
    /// Feature standard deviations from the fit set.
    pub sd: Vec<f64>,
    /// Logistic weights (bias last).
    pub weights: Vec<f64>,
}

/// Fit the signature classifier for one K on dev-fit seeds
/// 72001-72060 with the declared dev secret.
pub fn fit_signature_classifier(k: usize) -> SignatureClassifier {
    let mut xs: Vec<Vec<f64>> = Vec::new();
    let mut ys: Vec<f64> = Vec::new();
    for seed in 72001..=72060usize {
        let id = format!("DA3-EC-PLANT-k{k}-s{seed}");
        let task = generate_ec_with_secret(&id, DEV_SECRET)
            .expect("dev-fit generation must succeed within caps");
        let planted: HashSet<usize> = task.planted.iter().copied().collect();
        for i in 0..task.presented.tiles.len() {
            xs.push(tile_signature(&task.presented, i));
            ys.push(if planted.contains(&i) { 1.0 } else { 0.0 });
        }
    }
    fit_logistic(&xs, &ys)
}

/// Deterministic logistic regression (full-batch gradient
/// descent, class-weighted so planted/decoy imbalance does not
/// dominate). Shared shape with the floor module's classifier.
pub fn fit_logistic(xs: &[Vec<f64>], ys: &[f64]) -> SignatureClassifier {
    let d = xs.first().map_or(0, |x| x.len());
    let n = xs.len() as f64;
    let mut mean = vec![0f64; d];
    for x in xs {
        for j in 0..d {
            mean[j] += x[j] / n;
        }
    }
    let mut sd = vec![0f64; d];
    for x in xs {
        for j in 0..d {
            sd[j] += (x[j] - mean[j]).powi(2) / n;
        }
    }
    for s in &mut sd {
        *s = s.sqrt().max(1e-9);
    }
    let pos = ys.iter().sum::<f64>().max(1.0);
    let neg = (n - pos).max(1.0);
    let mut w = vec![0f64; d + 1];
    let lr = 0.5;
    for _ in 0..400 {
        let mut grad = vec![0f64; d + 1];
        for (x, &y) in xs.iter().zip(ys) {
            let mut z = w[d];
            for j in 0..d {
                z += w[j] * (x[j] - mean[j]) / sd[j];
            }
            let pred = 1.0 / (1.0 + (-z).exp());
            let cw = if y > 0.5 {
                n / (2.0 * pos)
            } else {
                n / (2.0 * neg)
            };
            let err = (pred - y) * cw;
            for j in 0..d {
                grad[j] += err * (x[j] - mean[j]) / sd[j] / n;
            }
            grad[d] += err / n;
        }
        for j in 0..=d {
            w[j] -= lr * grad[j];
        }
    }
    SignatureClassifier {
        mean,
        sd,
        weights: w,
    }
}

impl SignatureClassifier {
    /// Planted-probability score for one feature vector.
    pub fn score(&self, x: &[f64]) -> f64 {
        let d = self.mean.len();
        let mut z = self.weights[d];
        for j in 0..d {
            z += self.weights[j] * (x[j] - self.mean[j]) / self.sd[j];
        }
        1.0 / (1.0 + (-z).exp())
    }
}

/// Top-K tiles by frozen signature score (1 candidate).
pub fn signature_topk(p: &EcPresented, clf: &SignatureClassifier) -> Vec<usize> {
    let mut scored: Vec<(usize, f64)> = (0..p.tiles.len())
        .map(|i| (i, clf.score(&tile_signature(p, i))))
        .collect();
    scored.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap().then(a.0.cmp(&b.0)));
    scored.iter().take(p.k).map(|(i, _)| *i).collect()
}

/// Marginal vote: rank tiles by mean cell degree rarity plus
/// pair co-occurrence rarity (no global reasoning), take top K.
/// Degrees are equal by construction, so this is near-tie
/// breaking by co-occurrence; declared, not hidden.
fn marginal_vote(p: &EcPresented) -> Vec<usize> {
    let deg = cell_degrees(p);
    let mut scored: Vec<(usize, f64)> = (0..p.tiles.len())
        .map(|i| {
            let sig = tile_signature(p, i);
            let rarity: f64 = p.tiles[i].iter().map(|&c| 1.0 / deg[c] as f64).sum();
            (i, rarity - 0.01 * sig[4])
        })
        .collect();
    scored.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap().then(a.0.cmp(&b.0)));
    scored.iter().take(p.k).map(|(i, _)| *i).collect()
}

/// Swap-ascent (first or best improvement) from greedy,
/// signature, and random starts, budget-counted per evaluated
/// swap candidate. Returns (best selection, ended-at-non-exact-
/// local-optimum flag for the last completed ascent).
fn swap_ascent(
    p: &EcPresented,
    rng: &mut Rng,
    budget: usize,
    best_improvement: bool,
    clf: &SignatureClassifier,
) -> (Vec<usize>, bool) {
    let mut evals = 0usize;
    let mut starts: Vec<Vec<usize>> = vec![greedy_max_gain(p, rng, p.k), signature_topk(p, clf)];
    for _ in 0..64 {
        starts.push(random_selection(p, rng));
    }
    let mut best: Vec<usize> = Vec::new();
    let mut best_fit = i64::MIN;
    let mut local_opt_non_exact = false;
    for start in starts {
        if evals >= budget {
            break;
        }
        let mut sel = start;
        let mut cur = ec_fitness(p, &sel);
        evals += 1;
        loop {
            if cur == p.cells as i64 || evals >= budget {
                break;
            }
            let in_sel: HashSet<usize> = sel.iter().copied().collect();
            let mut move_found: Option<(usize, usize, i64)> = None;
            'scan: for pos in 0..sel.len() {
                for cand in 0..p.tiles.len() {
                    if in_sel.contains(&cand) {
                        continue;
                    }
                    if evals >= budget {
                        break 'scan;
                    }
                    let old = sel[pos];
                    sel[pos] = cand;
                    let fit = ec_fitness(p, &sel);
                    evals += 1;
                    sel[pos] = old;
                    if fit > cur {
                        if best_improvement {
                            if move_found.map_or(true, |(_, _, f)| fit > f) {
                                move_found = Some((pos, cand, fit));
                            }
                        } else {
                            move_found = Some((pos, cand, fit));
                            break 'scan;
                        }
                    }
                }
            }
            match move_found {
                Some((pos, cand, fit)) => {
                    sel[pos] = cand;
                    cur = fit;
                }
                None => {
                    if evals < budget {
                        local_opt_non_exact = cur < p.cells as i64;
                    }
                    break;
                }
            }
        }
        if cur > best_fit {
            best_fit = cur;
            best = sel;
            if is_exact_cover(p, &best) {
                break;
            }
        }
    }
    (best, local_opt_non_exact)
}

/// Focused WalkSAT: pick a gap/overlap cell, swap a tile
/// touching it (or a random selected tile for a gap) with a
/// tile containing the gap cell; noise 0.2 random swap, else
/// best-fitness swap among focused candidates. Every evaluated
/// swap candidate counts.
fn walksat_ec(p: &EcPresented, rng: &mut Rng, budget: usize) -> Vec<usize> {
    let mut evals = 0usize;
    let mut best: Vec<usize> = Vec::new();
    let mut best_fit = i64::MIN;
    while evals < budget {
        let mut sel = random_selection(p, rng);
        let mut cur = ec_fitness(p, &sel);
        evals += 1;
        while evals < budget && cur < p.cells as i64 {
            let mut count = vec![0usize; p.cells];
            for &i in &sel {
                for &c in &p.tiles[i] {
                    count[c] += 1;
                }
            }
            let bad: Vec<usize> = (0..p.cells).filter(|&c| count[c] != 1).collect();
            if bad.is_empty() {
                break;
            }
            let cell = bad[rng.below(bad.len())];
            let in_sel: HashSet<usize> = sel.iter().copied().collect();
            // Focused candidates: tiles containing the bad cell
            // (for a gap) swapped against a selected tile that
            // overlaps, or any selected tile.
            let cands: Vec<usize> = (0..p.tiles.len())
                .filter(|&i| !in_sel.contains(&i) && p.tiles[i].contains(&cell))
                .collect();
            if cands.is_empty() {
                break;
            }
            if rng.below(1000) < 200 {
                // Noise move: random focused swap, 1 evaluation.
                let cand = cands[rng.below(cands.len())];
                let pos = rng.below(sel.len());
                sel[pos] = cand;
                cur = ec_fitness(p, &sel);
                evals += 1;
            } else {
                let mut best_move: Option<(usize, usize, i64)> = None;
                'scan: for &cand in &cands {
                    for pos in 0..sel.len() {
                        if evals >= budget {
                            break 'scan;
                        }
                        let old = sel[pos];
                        sel[pos] = cand;
                        let fit = ec_fitness(p, &sel);
                        evals += 1;
                        sel[pos] = old;
                        if best_move.map_or(true, |(_, _, f)| fit > f) {
                            best_move = Some((pos, cand, fit));
                        }
                    }
                }
                match best_move {
                    Some((pos, cand, fit)) => {
                        sel[pos] = cand;
                        cur = fit;
                    }
                    None => break,
                }
            }
        }
        if cur > best_fit {
            best_fit = cur;
            best = sel;
            if is_exact_cover(p, &best) {
                break;
            }
        }
    }
    best
}

/// Simulated annealing over single-tile swaps; each proposal is
/// 1 candidate evaluation.
fn annealing_ec(p: &EcPresented, rng: &mut Rng, budget: usize) -> Vec<usize> {
    let mut evals = 0usize;
    let mut sel = random_selection(p, rng);
    let mut cur = ec_fitness(p, &sel);
    evals += 1;
    let mut best = sel.clone();
    let mut best_fit = cur;
    while evals < budget {
        let frac = evals as f64 / budget as f64;
        let temp = 2.0 * (1.0 - frac) + 0.05;
        let pos = rng.below(sel.len());
        let in_sel: HashSet<usize> = sel.iter().copied().collect();
        let mut cand = rng.below(p.tiles.len());
        while in_sel.contains(&cand) {
            cand = rng.below(p.tiles.len());
        }
        let old = sel[pos];
        sel[pos] = cand;
        let fit = ec_fitness(p, &sel);
        evals += 1;
        let accept = fit >= cur
            || (rng.next_u64() as f64 / u64::MAX as f64) < ((fit - cur) as f64 / temp).exp();
        if accept {
            cur = fit;
            if fit > best_fit {
                best_fit = fit;
                best = sel.clone();
                if is_exact_cover(p, &best) {
                    break;
                }
            }
        } else {
            sel[pos] = old;
        }
    }
    best
}

/// Beam search over partial disjoint selections; every
/// candidate expansion counts against the budget (locked).
fn beam_ec(p: &EcPresented, width: usize, budget: usize) -> Vec<usize> {
    let mut evals = 0usize;
    // State: (selection, covered mask as Vec<bool> via counts)
    let mut states: Vec<Vec<usize>> = vec![Vec::new()];
    for _depth in 0..p.k {
        let mut next: Vec<(i64, Vec<usize>)> = Vec::new();
        for sel in &states {
            let in_sel: HashSet<usize> = sel.iter().copied().collect();
            let mut covered = vec![false; p.cells];
            for &i in sel {
                for &c in &p.tiles[i] {
                    covered[c] = true;
                }
            }
            for cand in 0..p.tiles.len() {
                if in_sel.contains(&cand) {
                    continue;
                }
                if evals >= budget {
                    break;
                }
                evals += 1;
                // Only disjoint expansions keep exact cover alive.
                if p.tiles[cand].iter().any(|&c| covered[c]) {
                    continue;
                }
                let mut ns = sel.clone();
                ns.push(cand);
                next.push((ec_fitness(p, &ns), ns));
            }
            if evals >= budget {
                break;
            }
        }
        if next.is_empty() {
            // Budget exhausted or dead end: return best partial
            // padded with arbitrary unused tiles (never exact
            // unless it already is, which length prevents).
            let mut sel = states.into_iter().next().unwrap_or_default();
            let in_sel: HashSet<usize> = sel.iter().copied().collect();
            for i in 0..p.tiles.len() {
                if sel.len() >= p.k {
                    break;
                }
                if !in_sel.contains(&i) {
                    sel.push(i);
                }
            }
            return sel;
        }
        next.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        next.dedup_by(|a, b| {
            let mut x = a.1.clone();
            let mut y = b.1.clone();
            x.sort_unstable();
            y.sort_unstable();
            x == y
        });
        states = next.into_iter().take(width).map(|(_, s)| s).collect();
        if evals >= budget && states.first().map_or(0, |s| s.len()) < p.k {
            // Locked counting: expansions exhausted the budget
            // before a complete candidate existed.
            let mut sel = states.into_iter().next().unwrap_or_default();
            let in_sel: HashSet<usize> = sel.iter().copied().collect();
            for i in 0..p.tiles.len() {
                if sel.len() >= p.k {
                    break;
                }
                if !in_sel.contains(&i) {
                    sel.push(i);
                }
            }
            return sel;
        }
    }
    states.into_iter().next().unwrap_or_default()
}

/// Run one named cheap solver with the locked 30K budget.
/// Returns the selection; success is `is_exact_cover`.
pub fn cheap_solve_ec(
    name: &str,
    p: &EcPresented,
    rng_seed: u64,
    clf: &SignatureClassifier,
) -> Vec<usize> {
    let budget = 30 * p.k;
    let mut rng = Rng::new(rng_seed);
    match name {
        "greedy-max-gain" => greedy_max_gain(p, &mut rng, budget),
        "marginal-vote" => marginal_vote(p),
        "signature-topk" => signature_topk(p, clf),
        "swap-ascent-first" => swap_ascent(p, &mut rng, budget, false, clf).0,
        "swap-ascent-best" => swap_ascent(p, &mut rng, budget, true, clf).0,
        "walksat-focused" => walksat_ec(p, &mut rng, budget),
        "annealing" => annealing_ec(p, &mut rng, budget),
        "beam-8" => beam_ec(p, 8, budget),
        "beam-32" => beam_ec(p, 32, budget),
        "random-priced" => {
            let mut best = random_selection(p, &mut rng);
            let mut best_fit = ec_fitness(p, &best);
            for _ in 1..budget {
                let sel = random_selection(p, &mut rng);
                let fit = ec_fitness(p, &sel);
                if fit > best_fit {
                    best_fit = fit;
                    best = sel;
                    if is_exact_cover(p, &best) {
                        break;
                    }
                }
            }
            best
        }
        _ => Vec::new(),
    }
}

/// Diagnostic (outside the cheap bar, priced separately):
/// single random-start first-improvement swap ascent with a
/// 100_000-evaluation diagnostic budget, run to a genuine
/// fitness local optimum. Returns true iff it ends at a
/// non-exact local optimum. The 30K cheap budget truncates
/// before a full neighbourhood scan completes, so the locked
/// cheap run itself cannot measure this rate; this diagnostic
/// can, and is never counted as a cheap solver.
pub fn fitness_local_optimum_diagnostic(p: &EcPresented, rng_seed: u64) -> bool {
    let mut rng = Rng::new(rng_seed);
    let mut sel = random_selection(p, &mut rng);
    let mut cur = ec_fitness(p, &sel);
    let mut evals = 1usize;
    loop {
        if cur == p.cells as i64 {
            return false;
        }
        let in_sel: HashSet<usize> = sel.iter().copied().collect();
        let mut improved = false;
        'scan: for pos in 0..sel.len() {
            for cand in 0..p.tiles.len() {
                if in_sel.contains(&cand) {
                    continue;
                }
                if evals >= 100_000 {
                    return false;
                }
                let old = sel[pos];
                sel[pos] = cand;
                let fit = ec_fitness(p, &sel);
                evals += 1;
                if fit > cur {
                    cur = fit;
                    improved = true;
                    break 'scan;
                }
                sel[pos] = old;
            }
        }
        if !improved {
            return cur < p.cells as i64;
        }
    }
}

/// Ablated presented instance: decoys removed (only the K
/// planted tiles remain, order preserved). Greedy/signature on
/// this must succeed; on the full instance they must not.
pub fn ablated_presented(task: &EcTask) -> EcPresented {
    EcPresented {
        k: task.k,
        cells: task.presented.cells,
        tiles: task
            .planted
            .iter()
            .map(|&i| task.presented.tiles[i])
            .collect(),
    }
}

/// Per-K measurement counts for EC-PLANT.
#[derive(Debug, Clone)]
pub struct EcCellResult {
    /// K for this cell.
    pub k: usize,
    /// Tasks in the cell.
    pub total: usize,
    /// Generation failures (attempt cap exceeded).
    pub generation_failures: usize,
    /// Honest DLX strict-correct.
    pub honest: usize,
    /// Certificate-verified (independent recount = 1).
    pub certificate: usize,
    /// Unique-ideal count.
    pub unique: usize,
    /// Prompt leaks.
    pub leaks: usize,
    /// Degree-regular (all cells degree 8) count.
    pub degree_regular: usize,
    /// Cheap strict-correct counts by name.
    pub baselines: Vec<(&'static str, usize)>,
    /// Signature balanced accuracy (planted vs decoy).
    pub signature_balanced_accuracy: f64,
    /// Exact recovery by top-K signature.
    pub signature_exact: usize,
    /// Ablation: greedy correct on ablated / full.
    pub ablation_greedy_ablated: usize,
    /// Ablation: greedy correct on full.
    pub ablation_greedy_full: usize,
    /// Ablation: signature correct on ablated.
    pub ablation_signature_ablated: usize,
    /// Ablation: signature correct on full.
    pub ablation_signature_full: usize,
    /// Total uniqueness rejections across the cell.
    pub uniqueness_rejections: usize,
    /// Total configuration shuffles across the cell.
    pub config_shuffles: usize,
    /// Mean honest DLX nodes.
    pub mean_honest_nodes: f64,
    /// Max honest DLX nodes.
    pub max_honest_nodes: usize,
    /// Mean effective branching (diagnostic).
    pub mean_effective_branching: f64,
    /// Non-exact fitness local-optimum rate (diagnostic).
    pub local_optimum_non_exact: usize,
}

/// Measure EC-PLANT ids with a secret. Classifier fitted on
/// dev-fit seeds only, frozen before evaluation.
pub fn measure_ec_ids(ids: &[String], secret: u128) -> Vec<EcCellResult> {
    let mut cells: Vec<EcCellResult> = Vec::new();
    for &k in &[12usize, 16, 20] {
        let cell_ids: Vec<&String> = ids.iter().filter(|id| parse_ec_id(id) == Some(k)).collect();
        if cell_ids.is_empty() {
            continue;
        }
        let clf = fit_signature_classifier(k);
        let mut r = EcCellResult {
            k,
            total: cell_ids.len(),
            generation_failures: 0,
            honest: 0,
            certificate: 0,
            unique: 0,
            leaks: 0,
            degree_regular: 0,
            baselines: ec_cheap_baselines().iter().map(|n| (*n, 0)).collect(),
            signature_balanced_accuracy: 0.0,
            signature_exact: 0,
            ablation_greedy_ablated: 0,
            ablation_greedy_full: 0,
            ablation_signature_ablated: 0,
            ablation_signature_full: 0,
            uniqueness_rejections: 0,
            config_shuffles: 0,
            mean_honest_nodes: 0.0,
            max_honest_nodes: 0,
            mean_effective_branching: 0.0,
            local_optimum_non_exact: 0,
        };
        let (mut tp, mut fn_, mut tn, mut fp) = (0usize, 0usize, 0usize, 0usize);
        let mut node_sum = 0usize;
        let mut branch_sum = 0f64;
        for (idx, id) in cell_ids.iter().enumerate() {
            let task = match generate_ec_with_secret(id, secret) {
                Some(t) => t,
                None => {
                    r.generation_failures += 1;
                    continue;
                }
            };
            r.uniqueness_rejections += task.uniqueness_rejections;
            r.config_shuffles += task.config_shuffles;
            let (honest, nodes) = honest_solve_ec(&task.presented);
            node_sum += nodes;
            r.max_honest_nodes = r.max_honest_nodes.max(nodes);
            if honest.as_deref() == Some(task.planted.as_slice()) {
                r.honest += 1;
            }
            if verify_ec_certificate(&task) {
                r.certificate += 1;
            }
            if count_covers_independent(&task.presented, 2) == 1 {
                r.unique += 1;
            }
            if ec_prompt_leaks(&task) {
                r.leaks += 1;
            }
            if cell_degrees(&task.presented).iter().all(|&d| d == 8) {
                r.degree_regular += 1;
            }
            branch_sum += effective_branching(&task.presented);
            for (name, count) in &mut r.baselines {
                let sel = cheap_solve_ec(
                    name,
                    &task.presented,
                    0xEC3_0000 + (idx as u64) * 131 + k as u64,
                    &clf,
                );
                if is_exact_cover(&task.presented, &sel) {
                    *count += 1;
                }
            }
            // Signature quietness.
            let planted_set: HashSet<usize> = task.planted.iter().copied().collect();
            for i in 0..task.presented.tiles.len() {
                let pred = clf.score(&tile_signature(&task.presented, i)) >= 0.5;
                match (planted_set.contains(&i), pred) {
                    (true, true) => tp += 1,
                    (true, false) => fn_ += 1,
                    (false, false) => tn += 1,
                    (false, true) => fp += 1,
                }
            }
            let topk = signature_topk(&task.presented, &clf);
            if is_exact_cover(&task.presented, &topk) {
                r.signature_exact += 1;
                r.ablation_signature_full += 1;
            }
            // Ablation on the same id.
            let abl = ablated_presented(&task);
            let mut rng = Rng::new(0xAB1A_0000 + idx as u64);
            let g_abl = greedy_max_gain(&abl, &mut rng, 30 * k);
            if is_exact_cover(&abl, &g_abl) {
                r.ablation_greedy_ablated += 1;
            }
            let s_abl = signature_topk(&abl, &clf);
            if is_exact_cover(&abl, &s_abl) {
                r.ablation_signature_ablated += 1;
            }
            let mut rng = Rng::new(0xAB1B_0000 + idx as u64);
            let g_full = greedy_max_gain(&task.presented, &mut rng, 30 * k);
            if is_exact_cover(&task.presented, &g_full) {
                r.ablation_greedy_full += 1;
            }
            // Local-optimum diagnostic (priced, outside bar).
            if fitness_local_optimum_diagnostic(&task.presented, 0x10CA_0000 + idx as u64) {
                r.local_optimum_non_exact += 1;
            }
        }
        let sens = tp as f64 / (tp + fn_).max(1) as f64;
        let spec = tn as f64 / (tn + fp).max(1) as f64;
        r.signature_balanced_accuracy = (sens + spec) / 2.0;
        let done = (r.total - r.generation_failures).max(1) as f64;
        r.mean_honest_nodes = node_sum as f64 / done;
        r.mean_effective_branching = branch_sum / done;
        cells.push(r);
    }
    cells
}

/// Human-readable EC measurement, exact counts per cell.
pub fn format_ec_measurement(cells: &[EcCellResult]) -> String {
    let mut out = String::new();
    for r in cells {
        out.push_str(&format!(
            "EC-PLANT k={} total={} gen_fail={} honest={}/{} cert={}/{} unique={}/{} leaks={} degree8={}/{} sig_bal_acc={:.4} sig_exact={}/{} abl_greedy={}/{} abl_sig={}/{} uniq_reject={} config_shuffles={} mean_nodes={:.1} max_nodes={} mean_eff_branch={:.3} local_opt_non_exact={}/{}\n",
            r.k, r.total, r.generation_failures,
            r.honest, r.total, r.certificate, r.total, r.unique, r.total,
            r.leaks, r.degree_regular, r.total,
            r.signature_balanced_accuracy, r.signature_exact, r.total,
            r.ablation_greedy_ablated, r.ablation_greedy_full,
            r.ablation_signature_ablated, r.ablation_signature_full,
            r.uniqueness_rejections, r.config_shuffles,
            r.mean_honest_nodes, r.max_honest_nodes,
            r.mean_effective_branching, r.local_optimum_non_exact, r.total
        ));
        for (name, count) in &r.baselines {
            out.push_str(&format!("  cheap {name} {count}/{}\n", r.total));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dev_task(k: usize, seed: usize) -> EcTask {
        generate_ec_with_secret(&format!("DA3-EC-PLANT-k{k}-s{seed}"), DEV_SECRET)
            .expect("dev generation within caps")
    }

    #[test]
    fn exact_cover_planning_dev_invariants() {
        for seed in 71001..=71005usize {
            let task = dev_task(12, seed);
            assert_eq!(task.presented.tiles.len(), 96);
            assert_eq!(task.presented.cells, 48);
            assert!(cell_degrees(&task.presented).iter().all(|&d| d == 8));
            assert!(is_exact_cover(&task.presented, &task.planted));
            assert!(verify_ec_certificate(&task));
            assert!(!ec_prompt_leaks(&task));
            let (honest, nodes) = honest_solve_ec(&task.presented);
            assert_eq!(honest.as_deref(), Some(task.planted.as_slice()));
            assert!(nodes < HONEST_NODE_CAP);
        }
    }

    #[test]
    fn exact_cover_planning_fitness_and_ablation_dev() {
        let task = dev_task(12, 71010);
        assert_eq!(ec_fitness(&task.presented, &task.planted), 48);
        let abl = ablated_presented(&task);
        let clf = fit_signature_classifier(12);
        assert!(is_exact_cover(&abl, &signature_topk(&abl, &clf)));
        let mut rng = Rng::new(7);
        assert!(is_exact_cover(&abl, &greedy_max_gain(&abl, &mut rng, 360)));
    }

    #[test]
    fn exact_cover_planning_cheap_battery_runs_dev() {
        let task = dev_task(12, 71020);
        let clf = fit_signature_classifier(12);
        for name in ec_cheap_baselines() {
            let sel = cheap_solve_ec(name, &task.presented, 42, &clf);
            assert_eq!(sel.len(), 12, "{name} must return K tiles");
        }
    }

    #[test]
    fn exact_cover_planning_secret_changes_instance_dev() {
        let a = dev_task(12, 71030);
        let b = generate_ec_with_secret("DA3-EC-PLANT-k12-s71030", DEV_SECRET ^ 0xFFFF)
            .expect("dev generation within caps");
        assert_ne!(a.presented.tiles, b.presented.tiles);
        assert!(!a.prompt.contains(&DEV_SECRET.to_string()));
    }

    /// Locked B measurement (60 ids). Ignored by default: run
    /// only after fingerprint + yellow secret commitment, with
    /// the secret in `MIZAN_DIFFICULTY_V3_SECRET` (decimal u128,
    /// never printed).
    #[test]
    #[ignore = "measurement/dev gate: run explicitly with --ignored, never counted in default denominator"]
    fn exact_cover_planning_v3_measurement_60() {
        let secret: u128 = std::env::var("MIZAN_DIFFICULTY_V3_SECRET")
            .expect("secret env required for locked measurement")
            .parse()
            .expect("secret must be a decimal u128");
        let cells = measure_ec_ids(&locked_ec_ids(), secret);
        println!("{}", format_ec_measurement(&cells));
        assert_eq!(cells.len(), 3);
        for r in &cells {
            assert_eq!(r.total, 20);
        }
    }
    /// Dev measurement (seeds 71001-71020, dev secret): tuning
    /// evidence only, never a locked denominator.
    #[test]
    #[ignore = "measurement/dev gate: run explicitly with --ignored, never counted in default denominator"]
    fn exact_cover_planning_dev_measurement() {
        let mut ids = Vec::new();
        for k in [12usize, 16, 20] {
            for seed in 71001..=71020usize {
                ids.push(format!("DA3-EC-PLANT-k{k}-s{seed}"));
            }
        }
        let cells = measure_ec_ids(&ids, DEV_SECRET);
        println!("DEV {}", format_ec_measurement(&cells));
    }
}
