//! GRAPH-ISO + HS-PARITY weakest-link composition
//! (difficulty v8, diagnostic only).
//!
//! Locked design (yellow/LOCK-V8.md): a 6-regular circulant
//! base `i ~ i+-1, i+-a, i+-b (mod n)` with `a, b` drawn from
//! `3..=n/2-1`, distinct, then `s` degree-preserving switchings
//! in `G`; `H` is `G` under a planted uniform permutation.
//! Cells `(n, s) = (36, 9), (48, 18), (60, 30)`, plus a
//! composite cell coupling the `n = 60` graph task to HS-PARITY
//! at `n = 24` through `m[i] = 1 iff pi(i) > pi(i+1)`,
//! `i = 0..23`, presented as `A x = b xor m`.
//!
//! Declared traps (known to the attacker): 6-regularity makes
//! degree and 1-WL signatures exactly constant; the circulant
//! base gives rotation/reflection near-automorphisms with high
//! but imperfect edge agreement (deceptive local optima for
//! edge-agreement fitness); the spectrum stays near the
//! circulant spectrum. None of this is claimed to work: the
//! dev gate and the red re-attack judge it.
//!
//! Presentation hygiene: `G` is presented under an independent
//! uniform relabelling and `H` under the planted permutation,
//! so the required answer is the unique isomorphism between
//! the two presented graphs; adjacency lists are sorted. The
//! circulant label order, `a`, `b`, the switchings, the task
//! id, the seed and the secret never appear in a prompt
//! (checked mechanically).
//!
//! Rejection is declared and narrow: an attempt is redrawn
//! (attempt index inside the seed derivation, cap 10) only if
//! the exact isomorphism count `G -> H` capped at 2 is not
//! exactly 1, if regularity/connectivity fails, or if a
//! non-identity circulant rotation/reflection agrees on 100%
//! of edges. Never rejection on AUC, signature, or cheap
//! success (selection on the metric would inflate).
//!
//! Honest boundary: exact VF2/nauty/SAT solves these sizes in
//! practice and graph isomorphism is quasi-polynomial in
//! theory, so there is no computational hardness claim. The
//! load, if any, is relational recovery for a restricted
//! solver/model, not measured here. Diagnostic only; the
//! memorization ruler stays pass 0/11, fail 11/11, headline
//! refused, whatever this module measures. No model call and
//! no locked measurement happen in this module's dev gate.

use std::collections::HashMap;
use std::sync::OnceLock;
use std::time::Instant;

use crate::difficulty_asymmetry::{
    cheap_solve as hs_cheap_solve, generate_ablated_with_secret as hs_generate_ablated,
    generate_with_secret as hs_generate, gf2_rank, seed_from_id_and_secret, Answer, HsPresented,
    Presented, Rng,
};

/// Declared development secret (published in the fingerprint;
/// protects nothing). Locked measurement, if the dev gate ever
/// passes, uses a yellow-chosen secret committed by hash first.
pub const DEV_SECRET_V8: u128 = 0xDA8_2026_1228_DE81_0001_0002_0003_0008;

/// One locked cell: graph size `n`, switchings `s`, and whether
/// it is the composite GI+HS cell (graph part `n = 60, s = 30`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Cell {
    /// Number of vertices.
    pub n: usize,
    /// Number of degree-preserving switchings.
    pub s: usize,
    /// Composite GI+HS cell.
    pub composite: bool,
}

impl Cell {
    /// Short cell label used in reports.
    pub fn label(self) -> String {
        if self.composite {
            "comp-n60n24".to_string()
        } else {
            format!("n{}d6s{}", self.n, self.s)
        }
    }
}

/// The four locked cells, in denominator order.
pub fn locked_cells() -> [Cell; 4] {
    [
        Cell {
            n: 36,
            s: 9,
            composite: false,
        },
        Cell {
            n: 48,
            s: 18,
            composite: false,
        },
        Cell {
            n: 60,
            s: 30,
            composite: false,
        },
        Cell {
            n: 60,
            s: 30,
            composite: true,
        },
    ]
}

fn cell_id(cell: Cell, seed: usize) -> String {
    if cell.composite {
        format!("DA8-COMP-GI-HS-n60n24-s{seed}")
    } else {
        format!("DA8-GRAPH-ISO-n{}d6s{}-s{seed}", cell.n, cell.s)
    }
}

/// Locked denominator: 80 ids = 4 cells x seeds 151001-151020.
/// Never measured before the dev gate passes and yellow
/// approves the fingerprint and commits a secret.
pub fn locked_ids() -> Vec<String> {
    let mut ids = Vec::with_capacity(80);
    for cell in locked_cells() {
        for seed in 151001..=151020usize {
            ids.push(cell_id(cell, seed));
        }
    }
    ids
}

/// Dev gate ids: 4 cells x seeds 152001-152020 = 80 (bars are
/// per 20). Seeds 152021-152040 are the declared tuning reserve
/// and are not in the gate denominator; the worked example uses
/// seed 152040. Declared before the first gate run.
pub fn dev_gate_ids() -> Vec<String> {
    let mut ids = Vec::with_capacity(80);
    for cell in locked_cells() {
        for seed in 152001..=152020usize {
            ids.push(cell_id(cell, seed));
        }
    }
    ids
}

fn parse_id(id: &str) -> Option<(Cell, usize)> {
    for cell in locked_cells() {
        let prefix = if cell.composite {
            "DA8-COMP-GI-HS-n60n24-s".to_string()
        } else {
            format!("DA8-GRAPH-ISO-n{}d6s{}-s", cell.n, cell.s)
        };
        if let Some(seed) = id.strip_prefix(&prefix) {
            let seed: usize = seed.parse().ok()?;
            if seed == 0 {
                return None;
            }
            return Some((cell, seed));
        }
    }
    None
}

/// HS part of a composite task. Engine-private except `a` and
/// `b_bound`, which are presented; `x`, `b_plain` and `m` are
/// scorer-side only and never rendered.
#[derive(Debug, Clone)]
pub struct HsPart {
    /// Coefficient matrix `A` (24x24 over GF(2)).
    pub a: Vec<Vec<u8>>,
    /// Presented right-hand side `b xor m`.
    pub b_bound: Vec<u8>,
    /// Unbound right-hand side `b` (scorer-side).
    pub b_plain: Vec<u8>,
    /// Planted secret `x` (scorer-side).
    pub x: Vec<u8>,
    /// Binding mask `m[i] = 1 iff pi(i) > pi(i+1)` (scorer-side).
    pub m: Vec<u8>,
}

/// One generated task. `id` and `pi` are engine-private and
/// never rendered into `prompt`.
#[derive(Debug, Clone)]
pub struct GraphTask {
    /// Task id (engine-private).
    pub id: String,
    /// Cell.
    pub cell: Cell,
    /// Attempts used (1 = first draw accepted).
    pub attempts: usize,
    /// Presented `G` adjacency bitmasks (bit `v` of `g[u]`).
    pub g: Vec<u64>,
    /// Presented `H` adjacency bitmasks.
    pub h: Vec<u64>,
    /// Unique isomorphism `G -> H` (scorer-side certificate).
    pub pi: Vec<usize>,
    /// HS part for the composite cell.
    pub hs: Option<HsPart>,
    /// Rendered fair prompt (no id, seed, secret or answer).
    pub prompt: String,
}

fn adjacency_lists(adj: &[u64]) -> Vec<Vec<usize>> {
    adj.iter()
        .map(|mask| (0..adj.len()).filter(|v| mask >> v & 1 == 1).collect())
        .collect()
}

fn edge_list(adj: &[u64]) -> Vec<(usize, usize)> {
    let mut edges = Vec::new();
    for u in 0..adj.len() {
        for v in (u + 1)..adj.len() {
            if adj[u] >> v & 1 == 1 {
                edges.push((u, v));
            }
        }
    }
    edges
}

/// Edge-agreement fraction of a candidate mapping `f: G -> H`:
/// fraction of `G` edges whose image is an `H` edge. Reported
/// separately, never mixed with strict correctness.
pub fn edge_agreement(g: &[u64], h: &[u64], f: &[usize]) -> f64 {
    let edges = edge_list(g);
    if edges.is_empty() {
        return 0.0;
    }
    let matched = edges
        .iter()
        .filter(|&&(u, v)| h[f[u]] >> f[v] & 1 == 1)
        .count();
    matched as f64 / edges.len() as f64
}

/// Fraction of vertices mapped correctly.
pub fn correct_fraction(pi: &[usize], f: &[usize]) -> f64 {
    if pi.is_empty() {
        return 0.0;
    }
    pi.iter().zip(f).filter(|(a, b)| a == b).count() as f64 / pi.len() as f64
}

fn is_regular_connected(adj: &[u64], degree: usize) -> bool {
    let n = adj.len();
    if adj.iter().any(|mask| mask.count_ones() as usize != degree) {
        return false;
    }
    if (0..n).any(|u| adj[u] >> u & 1 == 1) {
        return false;
    }
    // Symmetry.
    for u in 0..n {
        for v in 0..n {
            if (adj[u] >> v & 1) != (adj[v] >> u & 1) {
                return false;
            }
        }
    }
    // Connectivity by BFS from 0.
    let mut seen = vec![false; n];
    let mut stack = vec![0usize];
    seen[0] = true;
    let mut count = 0usize;
    while let Some(u) = stack.pop() {
        count += 1;
        for v in 0..n {
            if adj[u] >> v & 1 == 1 && !seen[v] {
                seen[v] = true;
                stack.push(v);
            }
        }
    }
    count == n
}

/// Build one attempt: circulant base, `s` switchings, planted
/// permutation, independent presentation relabelling of `G`.
/// Returns presented `(g, h, pi)` and the maximum edge
/// agreement of a non-identity circulant rotation/reflection
/// composed with the planted map (in original labelling).
fn build_attempt(
    n: usize,
    s: usize,
    rng: &mut Rng,
) -> Option<(Vec<u64>, Vec<u64>, Vec<usize>, f64)> {
    // a, b uniform from 3..=n/2-1, distinct. (a+b=n and
    // 2a = 0 mod n are impossible in this range; checked anyway.)
    let hi = n / 2 - 1;
    if hi < 4 {
        return None;
    }
    let draw = |rng: &mut Rng| 3 + rng.below(hi - 2);
    let a = draw(rng);
    let mut b = draw(rng);
    while b == a {
        b = draw(rng);
    }
    if a + b == n || (2 * a) % n == 0 || (2 * b) % n == 0 {
        return None;
    }
    let mut adj = vec![0u64; n];
    for i in 0..n {
        for off in [1usize, a, b] {
            let j = (i + off) % n;
            adj[i] |= 1u64 << j;
            adj[j] |= 1u64 << i;
        }
    }
    if adj.iter().any(|mask| mask.count_ones() != 6) {
        return None;
    }
    // s degree-preserving switchings: two disjoint edges
    // rewired crosswise, no loop, no multi-edge.
    let mut edges = edge_list(&adj);
    let mut done = 0usize;
    let mut tries = 0usize;
    while done < s {
        tries += 1;
        if tries > 100_000 {
            return None;
        }
        let i1 = rng.below(edges.len());
        let i2 = rng.below(edges.len());
        if i1 == i2 {
            continue;
        }
        let (x1, y1) = edges[i1];
        let (x2, y2) = edges[i2];
        if x1 == x2 || x1 == y2 || y1 == x2 || y1 == y2 {
            continue;
        }
        let (p, q) = if rng.boolean() {
            ((x1, x2), (y1, y2))
        } else {
            ((x1, y2), (y1, x2))
        };
        if adj[p.0] >> p.1 & 1 == 1 || adj[q.0] >> q.1 & 1 == 1 {
            continue;
        }
        for (u, v) in [(x1, y1), (x2, y2)] {
            adj[u] &= !(1u64 << v);
            adj[v] &= !(1u64 << u);
        }
        for (u, v) in [p, q] {
            adj[u] |= 1u64 << v;
            adj[v] |= 1u64 << u;
        }
        edges = edge_list(&adj);
        done += 1;
    }
    // Planted permutation (original G labelling -> H labels)
    // and independent presentation relabelling of G.
    let mut planted: Vec<usize> = (0..n).collect();
    rng.shuffle(&mut planted);
    let mut present: Vec<usize> = (0..n).collect();
    rng.shuffle(&mut present);
    // Dihedral decoy agreement in original labelling:
    // candidate i -> planted[(i+k) mod n] and reflections.
    let mut dihedral_max = 0.0f64;
    for k in 0..n {
        for reflect in [false, true] {
            if k == 0 && !reflect {
                continue; // identity rotation is the planted map
            }
            let cand: Vec<usize> = (0..n)
                .map(|i| {
                    let src = if reflect {
                        (k + n - i) % n
                    } else {
                        (i + k) % n
                    };
                    planted[src]
                })
                .collect();
            // Agreement of cand as a map from original G to H:
            // build H masks in planted labels first (below), so
            // compute directly: edge (u,v) of G agrees iff
            // (cand[u], cand[v]) is the planted image of an edge,
            // i.e. iff (planted^-1 cand[u], planted^-1 cand[v])
            // is an edge of G. planted^-1 cand is the dihedral
            // map itself, so agreement is the fraction of G
            // edges mapped to G edges by the dihedral map.
            let _ = cand;
            let agree = edge_list(&adj)
                .iter()
                .filter(|&&(u, v)| {
                    let du = if reflect {
                        (k + n - u) % n
                    } else {
                        (u + k) % n
                    };
                    let dv = if reflect {
                        (k + n - v) % n
                    } else {
                        (v + k) % n
                    };
                    adj[du] >> dv & 1 == 1
                })
                .count();
            let frac = agree as f64 / (3 * n) as f64;
            if frac > dihedral_max {
                dihedral_max = frac;
            }
        }
    }
    let mut g = vec![0u64; n];
    let mut h = vec![0u64; n];
    for u in 0..n {
        for v in 0..n {
            if adj[u] >> v & 1 == 1 {
                g[present[u]] |= 1u64 << present[v];
                h[planted[u]] |= 1u64 << planted[v];
            }
        }
    }
    let mut pi = vec![0usize; n];
    for u in 0..n {
        pi[present[u]] = planted[u];
    }
    Some((g, h, pi, dihedral_max))
}

/// Integer vertex invariants preserved by any isomorphism:
/// triangle count, 2-neighbourhood size, 4-cycle count through
/// the vertex (sum over neighbour pairs of common neighbours),
/// distance histogram and sorted distances. Used only as exact
/// candidate pruning in the certificate counter; the honest
/// VF2 solver below does not use them.
fn invariant_key(adj: &[u64], u: usize) -> Vec<i64> {
    let n = adj.len();
    let nbrs: Vec<usize> = (0..n).filter(|v| adj[u] >> v & 1 == 1).collect();
    let mut tri = 0i64;
    let mut c4 = 0i64;
    for i in 0..nbrs.len() {
        for j in (i + 1)..nbrs.len() {
            if adj[nbrs[i]] >> nbrs[j] & 1 == 1 {
                tri += 1;
            }
            c4 += (adj[nbrs[i]] & adj[nbrs[j]]).count_ones() as i64;
        }
    }
    let mut two = 0u64;
    for &v in &nbrs {
        two |= adj[v];
    }
    two &= !(1u64 << u);
    two &= !adj[u];
    // BFS distances.
    let mut dist = vec![-1i64; n];
    dist[u] = 0;
    let mut frontier = vec![u];
    let mut d = 0i64;
    while !frontier.is_empty() {
        d += 1;
        let mut next = Vec::new();
        for &x in &frontier {
            for y in 0..n {
                if adj[x] >> y & 1 == 1 && dist[y] < 0 {
                    dist[y] = d;
                    next.push(y);
                }
            }
        }
        frontier = next;
    }
    let mut hist = vec![0i64; 13];
    for &dd in &dist {
        if dd >= 0 && (dd as usize) < hist.len() {
            hist[dd as usize] += 1;
        }
    }
    let mut sorted = dist.clone();
    sorted.sort_unstable();
    let mut key = vec![tri, two.count_ones() as i64, c4];
    key.extend(hist);
    key.extend(sorted);
    key
}

/// Exact count of isomorphisms `g -> h`, capped at `cap`.
/// Certificate-side code, separate from the honest solver:
/// dynamic vertex order (most mapped neighbours first),
/// candidates pruned by exact invariant class, adjacency to
/// the mapped set checked by bitmask equality.
pub fn count_isos_capped(g: &[u64], h: &[u64], cap: usize) -> usize {
    let n = g.len();
    if h.len() != n {
        return 0;
    }
    let mut classes: HashMap<Vec<i64>, Vec<usize>> = HashMap::new();
    for v in 0..n {
        classes.entry(invariant_key(h, v)).or_default().push(v);
    }
    let mut candidates: Vec<Vec<usize>> = Vec::with_capacity(n);
    for u in 0..n {
        match classes.get(&invariant_key(g, u)) {
            Some(list) => candidates.push(list.clone()),
            None => return 0,
        }
    }
    fn rec(
        g: &[u64],
        h: &[u64],
        candidates: &[Vec<usize>],
        map: &mut [i32],
        mapped_g: u64,
        mapped_h: u64,
        cap: usize,
        count: &mut usize,
    ) {
        if *count >= cap {
            return;
        }
        let n = g.len();
        if mapped_g.count_ones() as usize == n {
            *count += 1;
            return;
        }
        // Choose unmapped u with most mapped neighbours
        // (tie: smallest candidate class, then label).
        let mut best_u = usize::MAX;
        let mut best_key = (0usize, usize::MAX);
        for u in 0..n {
            if map[u] >= 0 {
                continue;
            }
            let key = (
                (g[u] & mapped_g).count_ones() as usize,
                usize::MAX - candidates[u].len(),
            );
            if best_u == usize::MAX || key > best_key {
                best_u = u;
                best_key = key;
            }
        }
        let u = best_u;
        // Image mask of u's mapped neighbours.
        let mut neighbour_images = 0u64;
        for w in 0..n {
            if map[w] >= 0 && g[u] >> w & 1 == 1 {
                neighbour_images |= 1u64 << map[w] as usize;
            }
        }
        for &v in &candidates[u] {
            if mapped_h >> v & 1 == 1 {
                continue;
            }
            if h[v] & mapped_h != neighbour_images {
                continue;
            }
            map[u] = v as i32;
            rec(
                g,
                h,
                candidates,
                map,
                mapped_g | (1u64 << u),
                mapped_h | (1u64 << v),
                cap,
                count,
            );
            map[u] = -1;
            if *count >= cap {
                return;
            }
        }
    }
    let mut map = vec![-1i32; n];
    let mut count = 0usize;
    rec(g, h, &candidates, &mut map, 0, 0, cap, &mut count);
    count
}

/// Certificate recheck report (a flag is not evidence; every
/// field is recomputed from the presented graphs and `pi`).
#[derive(Debug, Clone, Copy)]
pub struct CertificateReport {
    /// `pi` is a bijection.
    pub bijection: bool,
    /// `pi` preserves adjacency for every pair.
    pub adjacency_preserved: bool,
    /// Exact isomorphism count capped at 2.
    pub iso_count_capped2: usize,
    /// Both graphs 6-regular, connected, loopless, symmetric.
    pub regular_connected: bool,
}

impl CertificateReport {
    /// All certificate conditions hold.
    pub fn ok(&self) -> bool {
        self.bijection
            && self.adjacency_preserved
            && self.iso_count_capped2 == 1
            && self.regular_connected
    }
}

/// Recompute the certificate for a task from scratch.
pub fn certificate_report(task: &GraphTask) -> CertificateReport {
    let n = task.cell.n;
    let mut seen = vec![false; n];
    let mut bijection = task.pi.len() == n;
    for &v in &task.pi {
        if v >= n || seen[v] {
            bijection = false;
        } else {
            seen[v] = true;
        }
    }
    let mut adjacency_preserved = bijection;
    if bijection {
        for u in 0..n {
            for v in 0..n {
                if (task.g[u] >> v & 1) != (task.h[task.pi[u]] >> task.pi[v] & 1) {
                    adjacency_preserved = false;
                }
            }
        }
    }
    CertificateReport {
        bijection,
        adjacency_preserved,
        iso_count_capped2: count_isos_capped(&task.g, &task.h, 2),
        regular_connected: is_regular_connected(&task.g, 6) && is_regular_connected(&task.h, 6),
    }
}

/// Honest exact solver: VF2-style backtracking with feasibility
/// lookahead (frontier counts), no invariant signatures and no
/// planted information. Takes only the presented graphs.
pub fn honest_solve(g: &[u64], h: &[u64]) -> Option<Vec<usize>> {
    let n = g.len();
    if h.len() != n {
        return None;
    }
    fn rec(g: &[u64], h: &[u64], map: &mut [i32], mapped_g: u64, mapped_h: u64) -> bool {
        let n = g.len();
        if mapped_g.count_ones() as usize == n {
            return true;
        }
        // Frontier masks: unmapped vertices adjacent to mapped.
        let mut frontier_g = 0u64;
        let mut frontier_h = 0u64;
        for u in 0..n {
            if map[u] >= 0 {
                frontier_g |= g[u];
                frontier_h |= h[map[u] as usize];
            }
        }
        frontier_g &= !mapped_g;
        frontier_h &= !mapped_h;
        // Next u: frontier vertex with most mapped neighbours,
        // else any unmapped (start / new component).
        let mut best_u = usize::MAX;
        let mut best_score = 0usize;
        for u in 0..n {
            if map[u] >= 0 {
                continue;
            }
            let score = (g[u] & mapped_g).count_ones() as usize;
            if best_u == usize::MAX || score > best_score {
                best_u = u;
                best_score = score;
            }
        }
        let u = best_u;
        let mut neighbour_images = 0u64;
        for w in 0..n {
            if map[w] >= 0 && g[u] >> w & 1 == 1 {
                neighbour_images |= 1u64 << map[w] as usize;
            }
        }
        for v in 0..n {
            if mapped_h >> v & 1 == 1 {
                continue;
            }
            if g[u].count_ones() != h[v].count_ones() {
                continue;
            }
            if h[v] & mapped_h != neighbour_images {
                continue;
            }
            // VF2 lookahead: frontier and rest neighbour counts
            // must match (necessary for any extension).
            let fg = (g[u] & frontier_g).count_ones();
            let fh = (h[v] & frontier_h).count_ones();
            if fg != fh {
                continue;
            }
            let rg = g[u].count_ones() - (g[u] & mapped_g).count_ones() - fg;
            let rh = h[v].count_ones() - (h[v] & mapped_h).count_ones() - fh;
            if rg != rh {
                continue;
            }
            map[u] = v as i32;
            if rec(g, h, map, mapped_g | (1u64 << u), mapped_h | (1u64 << v)) {
                return true;
            }
            map[u] = -1;
        }
        false
    }
    let mut map = vec![-1i32; n];
    if rec(g, h, &mut map, 0, 0) {
        Some(map.iter().map(|&v| v as usize).collect())
    } else {
        None
    }
}

fn render_adjacency(name: &str, adj: &[u64]) -> String {
    let mut out = format!("Graph {name} adjacency lists (vertex: neighbours):\n");
    for (u, nbrs) in adjacency_lists(adj).iter().enumerate() {
        let list: Vec<String> = nbrs.iter().map(|v| v.to_string()).collect();
        out.push_str(&format!("{u}: {}\n", list.join(" ")));
    }
    out
}

/// Small solved example from dev seed 152040 (n = 12, s = 2),
/// fixed and public; identical in every prompt.
fn example_section() -> &'static str {
    static EXAMPLE: OnceLock<String> = OnceLock::new();
    EXAMPLE.get_or_init(|| {
        for attempt in 0..100usize {
            let seed = seed_from_id_and_secret(
                &format!("DA8-EXAMPLE-s152040#attempt{attempt}"),
                DEV_SECRET_V8,
            );
            let mut rng = Rng::new(seed);
            if let Some((g, h, pi, _)) = build_attempt(12, 2, &mut rng) {
                if count_isos_capped(&g, &h, 2) == 1 {
                    let pi_str: Vec<String> = pi.iter().map(|v| v.to_string()).collect();
                    return format!(
                        "Worked example (smaller, n = 12):\n{}{}Example answer:\nPI: {}\n\n",
                        render_adjacency("G", &g),
                        render_adjacency("H", &h),
                        pi_str.join(" ")
                    );
                }
            }
        }
        String::new()
    })
}

fn render_prompt(cell: Cell, g: &[u64], h: &[u64], hs: Option<&HsPart>) -> String {
    let n = cell.n;
    let mut out = String::new();
    out.push_str(&format!(
        "There are two undirected graphs G and H, each with {n} vertices \
         labelled 0..{} and each vertex of degree 6. H is a relabelling \
         of G: there is exactly one bijection pi from G vertices to H \
         vertices such that u and v are adjacent in G if and only if \
         pi(u) and pi(v) are adjacent in H, for every pair u, v. \
         Find pi in full.\n\n",
        n - 1
    ));
    out.push_str(example_section());
    out.push_str(&render_adjacency("G", g));
    out.push_str(&render_adjacency("H", h));
    if let Some(hs) = hs {
        out.push_str(
            "\nThere are also 24 unknown bits x0..x23 (each 0 or 1) and \
             24 equations below. Each equation is a sum modulo 2 \
             (parity): the listed variables add up to the given bit, \
             where addition is XOR (1+1=0). The equations as printed \
             are bound to pi as follows: for i = 0..23, let m[i] = 1 \
             if pi(i) > pi(i+1), else m[i] = 0. The printed right-hand \
             side of equation i is the true right-hand side XOR m[i]. \
             Exactly one assignment x satisfies the unbound equations. \
             Find pi and x in full.\nEquations:\n",
        );
        for (row, bi) in hs.a.iter().zip(&hs.b_bound) {
            let terms: Vec<String> = row
                .iter()
                .enumerate()
                .filter(|(_, v)| **v == 1)
                .map(|(j, _)| format!("x{j}"))
                .collect();
            let lhs = if terms.is_empty() {
                "0".to_string()
            } else {
                terms.join(" + ")
            };
            out.push_str(&format!("{lhs} = {bi} (mod 2)\n"));
        }
        out.push_str(&format!(
            "Answer format: exactly two lines, nothing else:\n\
             PI: <{n} labels separated by single spaces, pi(0) first>\n\
             X: <24 bits separated by single spaces, x0 first>\n\
             Every label 0..{} appears exactly once in the PI line. \
             No trailing punctuation. A difference only in whitespace \
             is a form defect, not a wrong answer; any wrong label or \
             bit is a wrong answer.\n",
            n - 1
        ));
    } else {
        out.push_str(&format!(
            "Answer format: exactly one line, nothing else:\n\
             PI: <{n} labels separated by single spaces, pi(0) first>\n\
             Every label 0..{} appears exactly once. No trailing \
             punctuation. A difference only in whitespace is a form \
             defect, not a wrong answer; any wrong label is a wrong \
             answer.\n",
            n - 1
        ));
    }
    out
}

/// Generate a task for a locked/dev id with an issuance secret.
/// Seed derivation (fingerprint): `seed_from_id_and_secret` over
/// `"{id}#attempt{attempt}"`, attempt redrawn only under the
/// declared rejection rules, cap 10 attempts.
pub fn generate_with_secret(id: &str, secret: u128) -> Option<GraphTask> {
    let (cell, seed_num) = parse_id(id)?;
    for attempt in 0..10usize {
        let seed = seed_from_id_and_secret(&format!("{id}#attempt{attempt}"), secret);
        let mut rng = Rng::new(seed);
        let Some((g, h, pi, dihedral_max)) = build_attempt(cell.n, cell.s, &mut rng) else {
            continue;
        };
        if dihedral_max >= 1.0 {
            continue;
        }
        if !is_regular_connected(&g, 6) || !is_regular_connected(&h, 6) {
            continue;
        }
        if count_isos_capped(&g, &h, 2) != 1 {
            continue;
        }
        let hs = if cell.composite {
            let hs_id = format!("DA-HS-PARITY-n24-s{seed_num}");
            let hs_task = hs_generate(&hs_id, secret)?;
            let (a, b_plain, x) = match (&hs_task.presented, &hs_task.answer) {
                (Presented::Hs(p), Answer::Bits(x)) => (p.a.clone(), p.b.clone(), x.clone()),
                _ => return None,
            };
            let m: Vec<u8> = (0..24).map(|i| (pi[i] > pi[i + 1]) as u8).collect();
            let b_bound: Vec<u8> = b_plain.iter().zip(&m).map(|(b, mi)| b ^ mi).collect();
            Some(HsPart {
                a,
                b_bound,
                b_plain,
                x,
                m,
            })
        } else {
            None
        };
        let prompt = render_prompt(cell, &g, &h, hs.as_ref());
        return Some(GraphTask {
            id: id.to_string(),
            cell,
            attempts: attempt + 1,
            g,
            h,
            pi,
            hs,
            prompt,
        });
    }
    None
}

/// Mechanical prompt-leak check: true if the prompt contains the
/// task id, the seed number as a standalone token in an id-like
/// string, the issuance secret (decimal or hex), the word
/// "seed", the exact pi sequence, or (composite) the exact x
/// sequence. Must be false for every task.
pub fn prompt_leaks(task: &GraphTask, secret: u128) -> bool {
    let pi_str: Vec<String> = task.pi.iter().map(|v| v.to_string()).collect();
    let mut leaks = task.prompt.contains(&task.id)
        || task.prompt.to_lowercase().contains("seed")
        || task.prompt.contains(&pi_str.join(" "))
        || task.prompt.contains(&secret.to_string())
        || task.prompt.contains(&format!("{secret:x}"));
    if let Some(hs) = &task.hs {
        let x_str: Vec<String> = hs.x.iter().map(|v| v.to_string()).collect();
        leaks = leaks || task.prompt.contains(&format!("X: {}", x_str.join(" ")));
    }
    leaks
}

/// Score a candidate pi: `(strict, correct_fraction,
/// edge_agreement)`. Strict is 1 only for the exact unique pi;
/// content and edge agreement are reported beside it, never
/// mixed into it.
pub fn score_pi(task: &GraphTask, f: &[usize]) -> (bool, f64, f64) {
    (
        f == task.pi.as_slice(),
        correct_fraction(&task.pi, f),
        edge_agreement(&task.g, &task.h, f),
    )
}

// ---- Signatures, Hungarian, spectral, WL, quietness ----

fn distances_from(adj: &[u64], u: usize) -> Vec<i64> {
    let n = adj.len();
    let mut dist = vec![-1i64; n];
    dist[u] = 0;
    let mut frontier = vec![u];
    let mut d = 0i64;
    while !frontier.is_empty() {
        d += 1;
        let mut next = Vec::new();
        for &x in &frontier {
            for y in 0..n {
                if adj[x] >> y & 1 == 1 && dist[y] < 0 {
                    dist[y] = d;
                    next.push(y);
                }
            }
        }
        frontier = next;
    }
    dist
}

/// Local signature per vertex, fixed components and weights
/// (declared before measurement): triangle count, clustering
/// coefficient, 2-neighbourhood size, eccentricity, distance
/// histogram (bins 1..=12), sorted distances. Dimensions are
/// z-normalised pooled over both graphs in
/// [`signature_distances`]; every dimension then has weight 1.
pub fn local_signatures(adj: &[u64]) -> Vec<Vec<f64>> {
    let n = adj.len();
    (0..n)
        .map(|u| {
            let nbrs: Vec<usize> = (0..n).filter(|v| adj[u] >> v & 1 == 1).collect();
            let mut tri = 0usize;
            for i in 0..nbrs.len() {
                for j in (i + 1)..nbrs.len() {
                    if adj[nbrs[i]] >> nbrs[j] & 1 == 1 {
                        tri += 1;
                    }
                }
            }
            let deg = nbrs.len() as f64;
            let clustering = if deg > 1.0 {
                2.0 * tri as f64 / (deg * (deg - 1.0))
            } else {
                0.0
            };
            let mut two = 0u64;
            for &v in &nbrs {
                two |= adj[v];
            }
            two &= !(1u64 << u);
            two &= !adj[u];
            let dist = distances_from(adj, u);
            let ecc = *dist.iter().max().unwrap_or(&0) as f64;
            let mut sig = vec![tri as f64, clustering, two.count_ones() as f64, ecc];
            for bin in 1..=12i64 {
                sig.push(dist.iter().filter(|&&d| d == bin).count() as f64);
            }
            let mut sorted = dist.clone();
            sorted.sort_unstable();
            sig.extend(sorted.iter().map(|&d| d as f64));
            sig
        })
        .collect()
}

/// Degree signature (constant 6 on this family, by design).
pub fn degree_signatures(adj: &[u64]) -> Vec<Vec<f64>> {
    adj.iter().map(|m| vec![m.count_ones() as f64]).collect()
}

/// WL colours per vertex for rounds `0..=3` (round 0 = degree).
/// On a regular graph every round stays constant; that is the
/// declared trap, measured not assumed.
pub fn wl_colours(adj: &[u64]) -> Vec<Vec<u64>> {
    let n = adj.len();
    let mut colours: Vec<Vec<u64>> = (0..n).map(|u| vec![adj[u].count_ones() as u64]).collect();
    for _round in 1..=3 {
        let prev: Vec<u64> = colours.iter().map(|c| *c.last().unwrap()).collect();
        for u in 0..n {
            let mut nbr_colours: Vec<u64> = (0..n)
                .filter(|v| adj[u] >> v & 1 == 1)
                .map(|v| prev[v])
                .collect();
            nbr_colours.sort_unstable();
            let mut hash: u64 = 0xcbf2_9ce4_8422_2325 ^ prev[u];
            for c in nbr_colours {
                hash ^= c.wrapping_add(0x9e37_79b9_7f4a_7c15);
                hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
                hash ^= hash >> 29;
            }
            colours[u].push(hash);
        }
    }
    colours
}

/// WL distance matrix: number of mismatching rounds `1..=rounds`.
pub fn wl_distances(g: &[u64], h: &[u64], rounds: usize) -> Vec<Vec<f64>> {
    let cg = wl_colours(g);
    let ch = wl_colours(h);
    (0..g.len())
        .map(|u| {
            (0..h.len())
                .map(|v| (1..=rounds).filter(|&r| cg[u][r] != ch[v][r]).count() as f64)
                .collect()
        })
        .collect()
}

/// Jacobi eigenvalue decomposition of a symmetric matrix.
/// Returns `(eigenvalues, eigenvectors)` with `vecs[k][u]` the
/// `u` component of the `k`-th eigenvector (unsorted).
fn jacobi_eigen(matrix: &[Vec<f64>]) -> (Vec<f64>, Vec<Vec<f64>>) {
    let n = matrix.len();
    let mut a = matrix.to_vec();
    let mut v = vec![vec![0.0f64; n]; n];
    for i in 0..n {
        v[i][i] = 1.0;
    }
    for _sweep in 0..100 {
        let mut off = 0.0f64;
        for i in 0..n {
            for j in (i + 1)..n {
                off += a[i][j] * a[i][j];
            }
        }
        if off < 1e-24 {
            break;
        }
        for p in 0..n {
            for q in (p + 1)..n {
                if a[p][q].abs() < 1e-15 {
                    continue;
                }
                let theta = (a[q][q] - a[p][p]) / (2.0 * a[p][q]);
                let t = theta.signum() / (theta.abs() + (theta * theta + 1.0).sqrt());
                let c = 1.0 / (t * t + 1.0).sqrt();
                let s = t * c;
                for k in 0..n {
                    let akp = a[k][p];
                    let akq = a[k][q];
                    a[k][p] = c * akp - s * akq;
                    a[k][q] = s * akp + c * akq;
                }
                for k in 0..n {
                    let apk = a[p][k];
                    let aqk = a[q][k];
                    a[p][k] = c * apk - s * aqk;
                    a[q][k] = s * apk + c * aqk;
                }
                for k in 0..n {
                    let vkp = v[k][p];
                    let vkq = v[k][q];
                    v[k][p] = c * vkp - s * vkq;
                    v[k][q] = s * vkp + c * vkq;
                }
            }
        }
    }
    let values: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    // vecs[k][u]: eigenvector k is column k of v.
    let vecs: Vec<Vec<f64>> = (0..n).map(|k| (0..n).map(|u| v[u][k]).collect()).collect();
    (values, vecs)
}

/// Spectral signature: top 8 eigenvectors by absolute
/// eigenvalue, component `|lambda_k| * |vec_k[u]|`. Sign
/// treatment declared before measurement: absolute value
/// (degenerate eigenspaces keep an arbitrary Jacobi basis;
/// that weakness of this cheap solver is declared, not hidden).
pub fn spectral_signatures(adj: &[u64]) -> Vec<Vec<f64>> {
    let n = adj.len();
    let matrix: Vec<Vec<f64>> = (0..n)
        .map(|u| {
            (0..n)
                .map(|v| if adj[u] >> v & 1 == 1 { 1.0 } else { 0.0 })
                .collect()
        })
        .collect();
    let (values, vecs) = jacobi_eigen(&matrix);
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&i, &j| {
        values[j]
            .abs()
            .partial_cmp(&values[i].abs())
            .unwrap()
            .then(values[j].partial_cmp(&values[i]).unwrap())
    });
    let top: Vec<usize> = order.into_iter().take(8.min(n)).collect();
    (0..n)
        .map(|u| {
            top.iter()
                .map(|&k| values[k].abs() * vecs[k][u].abs())
                .collect()
        })
        .collect()
}

/// Squared-Euclidean signature distance matrix with pooled
/// z-normalisation per dimension (zero-variance dimensions
/// contribute 0). Fixed weights: 1 per normalised dimension.
pub fn signature_distances(sg: &[Vec<f64>], sh: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let dims = sg.first().map_or(0, |s| s.len());
    let mut sd = vec![0.0f64; dims];
    for d in 0..dims {
        let vals: Vec<f64> = sg.iter().chain(sh.iter()).map(|s| s[d]).collect();
        let mean = vals.iter().sum::<f64>() / vals.len() as f64;
        let var = vals.iter().map(|x| (x - mean) * (x - mean)).sum::<f64>() / vals.len() as f64;
        sd[d] = var.sqrt();
    }
    sg.iter()
        .map(|a| {
            sh.iter()
                .map(|b| {
                    (0..dims)
                        .filter(|&d| sd[d] > 1e-12)
                        .map(|d| {
                            let diff = (a[d] - b[d]) / sd[d];
                            diff * diff
                        })
                        .sum()
                })
                .collect()
        })
        .collect()
}

/// Quietness of a signature distance matrix against the true
/// pi: `(AUC, top1)`. AUC = probability that the correct
/// pair's distance is smaller than a random wrong pair's
/// (ties count 1/2). Top-1 = fraction of vertices whose
/// nearest signature (first index on ties) is the true image.
pub fn quietness(dist: &[Vec<f64>], pi: &[usize]) -> (f64, f64) {
    let n = pi.len();
    let mut wins = 0.0f64;
    let mut total = 0usize;
    let mut top1 = 0usize;
    for u in 0..n {
        let dc = dist[u][pi[u]];
        let mut best_v = 0usize;
        let mut best_d = f64::INFINITY;
        for v in 0..n {
            if dist[u][v] < best_d {
                best_d = dist[u][v];
                best_v = v;
            }
            if v != pi[u] {
                total += 1;
                if dc < dist[u][v] {
                    wins += 1.0;
                } else if dc == dist[u][v] {
                    wins += 0.5;
                }
            }
        }
        if best_v == pi[u] {
            top1 += 1;
        }
    }
    (wins / total as f64, top1 as f64 / n as f64)
}

/// Hungarian algorithm (min cost, square matrix, O(n^3)
/// potentials). Returns row -> column assignment.
pub fn hungarian(cost: &[Vec<f64>]) -> Vec<usize> {
    let n = cost.len();
    let mut u = vec![0.0f64; n + 1];
    let mut v = vec![0.0f64; n + 1];
    let mut p = vec![0usize; n + 1]; // p[j] = row assigned to column j (1-based)
    let mut way = vec![0usize; n + 1];
    for i in 1..=n {
        p[0] = i;
        let mut j0 = 0usize;
        let mut minv = vec![f64::INFINITY; n + 1];
        let mut used = vec![false; n + 1];
        loop {
            used[j0] = true;
            let i0 = p[j0];
            let mut delta = f64::INFINITY;
            let mut j1 = 0usize;
            for j in 1..=n {
                if used[j] {
                    continue;
                }
                let cur = cost[i0 - 1][j - 1] - u[i0] - v[j];
                if cur < minv[j] {
                    minv[j] = cur;
                    way[j] = j0;
                }
                if minv[j] < delta {
                    delta = minv[j];
                    j1 = j;
                }
            }
            for j in 0..=n {
                if used[j] {
                    u[p[j]] += delta;
                    v[j] -= delta;
                } else {
                    minv[j] -= delta;
                }
            }
            j0 = j1;
            if p[j0] == 0 {
                break;
            }
        }
        loop {
            let j1 = way[j0];
            p[j0] = p[j1];
            j0 = j1;
            if j0 == 0 {
                break;
            }
        }
    }
    let mut assignment = vec![0usize; n];
    for j in 1..=n {
        if p[j] > 0 {
            assignment[p[j] - 1] = j - 1;
        }
    }
    assignment
}

/// Greedy matching on a cost matrix: repeatedly take the
/// globally smallest remaining pair.
pub fn greedy_matching(cost: &[Vec<f64>]) -> Vec<usize> {
    let n = cost.len();
    let mut assignment = vec![usize::MAX; n];
    let mut used_col = vec![false; n];
    let mut pairs: Vec<(usize, usize)> = (0..n).flat_map(|u| (0..n).map(move |v| (u, v))).collect();
    pairs.sort_by(|&(u1, v1), &(u2, v2)| {
        cost[u1][v1]
            .partial_cmp(&cost[u2][v2])
            .unwrap()
            .then(u1.cmp(&u2))
            .then(v1.cmp(&v2))
    });
    for (u, v) in pairs {
        if assignment[u] == usize::MAX && !used_col[v] {
            assignment[u] = v;
            used_col[v] = true;
        }
    }
    assignment
}

// ---- Cheap solvers (attacker knows construction and cell) ----

/// Best label-space rotation/reflection candidate
/// `i -> (i+k) mod n` / `i -> (k-i) mod n` by edge agreement.
/// (Presentation labels are permuted, so this is expected to be
/// weak; it is a named baseline, not a hidden omission.)
pub fn best_dihedral(g: &[u64], h: &[u64]) -> Vec<usize> {
    let n = g.len();
    let mut best: Vec<usize> = (0..n).collect();
    let mut best_agree = -1.0f64;
    for k in 0..n {
        for reflect in [false, true] {
            let cand: Vec<usize> = (0..n)
                .map(|i| {
                    if reflect {
                        (k + n - i) % n
                    } else {
                        (i + k) % n
                    }
                })
                .collect();
            let agree = edge_agreement(g, h, &cand);
            if agree > best_agree {
                best_agree = agree;
                best = cand;
            }
        }
    }
    best
}

fn bfs_order(g: &[u64]) -> Vec<usize> {
    let n = g.len();
    let mut order = Vec::with_capacity(n);
    let mut seen = vec![false; n];
    for start in 0..n {
        if seen[start] {
            continue;
        }
        seen[start] = true;
        let mut frontier = vec![start];
        while !frontier.is_empty() {
            let mut next = Vec::new();
            for &u in &frontier {
                order.push(u);
                for v in 0..n {
                    if g[u] >> v & 1 == 1 && !seen[v] {
                        seen[v] = true;
                        next.push(v);
                    }
                }
            }
            frontier = next;
        }
    }
    order
}

/// Incremental neighbourhood assignment in BFS order. With
/// `width = 1` this is the greedy incremental solver; larger
/// widths are beam search. Each state expands to the top 10
/// unused images by incremental adjacency agreement with the
/// already-assigned set (edges and non-edges), tie-broken by
/// local-signature distance. State score is total agreement
/// pairs so far minus signature-distance tie-break penalty.
pub fn beam_incremental(g: &[u64], h: &[u64], width: usize) -> Vec<usize> {
    let n = g.len();
    let dist = signature_distances(&local_signatures(g), &local_signatures(h));
    let order = bfs_order(g);
    // State: (score, assignment with -1 unassigned, used mask)
    let mut states: Vec<(f64, Vec<i32>, u64)> = vec![(0.0, vec![-1; n], 0)];
    for (depth, &u) in order.iter().enumerate() {
        let mut next_states: Vec<(f64, Vec<i32>, u64)> = Vec::new();
        for (score, assign, used) in &states {
            // Image mask of u's assigned neighbours.
            let mut neighbour_images = 0u64;
            let mut assigned = 0usize;
            let mut assigned_neighbours = 0usize;
            for w in 0..n {
                if assign[w] >= 0 {
                    assigned += 1;
                    if g[u] >> w & 1 == 1 {
                        assigned_neighbours += 1;
                        neighbour_images |= 1u64 << assign[w] as usize;
                    }
                }
            }
            let mut cands: Vec<(f64, usize)> = Vec::new();
            for v in 0..n {
                if used >> v & 1 == 1 {
                    continue;
                }
                let adj_assigned = (h[v] & used).count_ones() as usize;
                let correct_edges = (h[v] & neighbour_images).count_ones() as usize;
                // Mismatches against assigned set.
                let mismatches =
                    (assigned_neighbours - correct_edges) + (adj_assigned - correct_edges);
                let agree_pairs = assigned - mismatches;
                let cand_score = agree_pairs as f64 - 0.001 * dist[u][v];
                cands.push((cand_score, v));
            }
            cands.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap().then(a.1.cmp(&b.1)));
            for (cand_score, v) in cands.into_iter().take(10) {
                let mut new_assign = assign.clone();
                new_assign[u] = v as i32;
                next_states.push((score + cand_score, new_assign, used | (1u64 << v)));
            }
            let _ = depth;
        }
        next_states.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
        next_states.truncate(width.max(1));
        states = next_states;
    }
    states[0].1.iter().map(|&v| v as usize).collect()
}

/// Percolation completion from seed pairs: repeatedly match the
/// unmatched pair with the most common matched neighbours
/// (threshold 2, tie by signature distance); if no pair reaches
/// the threshold, fall back to the smallest signature-distance
/// unmatched pair. Declared parameters, fixed before measuring.
pub fn percolation_from_seeds(g: &[u64], h: &[u64], seeds: &[(usize, usize)]) -> Vec<usize> {
    let n = g.len();
    let dist = signature_distances(&local_signatures(g), &local_signatures(h));
    let mut assign = vec![-1i32; n];
    let mut used = vec![false; n];
    for &(u, v) in seeds {
        if assign[u] < 0 && !used[v] {
            assign[u] = v as i32;
            used[v] = true;
        }
    }
    loop {
        let mut best: Option<(usize, f64, usize, usize)> = None; // (common, -dist, u, v)
        let mut fallback: Option<(f64, usize, usize)> = None;
        for u in 0..n {
            if assign[u] >= 0 {
                continue;
            }
            let mut neighbour_images = 0u64;
            for w in 0..n {
                if assign[w] >= 0 && g[u] >> w & 1 == 1 {
                    neighbour_images |= 1u64 << assign[w] as usize;
                }
            }
            for v in 0..n {
                if used[v] {
                    continue;
                }
                let common = (h[v] & neighbour_images).count_ones() as usize;
                let key = (common, -dist[u][v], u, v);
                if best.map_or(true, |b| key > b) {
                    best = Some(key);
                }
                let fb = (dist[u][v], u, v);
                if fallback.map_or(true, |f| fb < f) {
                    fallback = Some(fb);
                }
            }
        }
        let Some((common, _, bu, bv)) = best else {
            break;
        };
        let (u, v) = if common >= 2 {
            (bu, bv)
        } else {
            let (_, fu, fv) = fallback.unwrap();
            (fu, fv)
        };
        assign[u] = v as i32;
        used[v] = true;
    }
    assign.iter().map(|&v| v as usize).collect()
}

/// Percolation seeded from the strongest signatures: mutual
/// nearest-neighbour pairs under the local signature.
pub fn percolation_seeded(g: &[u64], h: &[u64]) -> Vec<usize> {
    let n = g.len();
    let dist = signature_distances(&local_signatures(g), &local_signatures(h));
    let mut seeds = Vec::new();
    for u in 0..n {
        let best_v =
            (0..n).min_by(|&a, &b| dist[u][a].partial_cmp(&dist[u][b]).unwrap().then(a.cmp(&b)));
        if let Some(v) = best_v {
            let best_u = (0..n)
                .min_by(|&a, &b| dist[a][v].partial_cmp(&dist[b][v]).unwrap().then(a.cmp(&b)));
            if best_u == Some(u) {
                seeds.push((u, v));
            }
        }
    }
    percolation_from_seeds(g, h, &seeds)
}

/// FAQ / Frank-Wolfe graduated assignment: maximise
/// `<P, A_G P A_H>` over the Birkhoff polytope, initialised
/// from local-signature similarity (Sinkhorn doubly-stochastic
/// projection), at most 200 Frank-Wolfe iterations with exact
/// line search, rounded by Hungarian on the final `P`.
pub fn faq_graduated(g: &[u64], h: &[u64]) -> Vec<usize> {
    let n = g.len();
    let dist = signature_distances(&local_signatures(g), &local_signatures(h));
    let mut p: Vec<Vec<f64>> = dist
        .iter()
        .map(|row| row.iter().map(|d| (-d).exp()).collect())
        .collect();
    // Sinkhorn projection to doubly stochastic.
    for _ in 0..200 {
        for row in p.iter_mut() {
            let sum: f64 = row.iter().sum();
            if sum > 0.0 {
                for x in row.iter_mut() {
                    *x /= sum;
                }
            }
        }
        for v in 0..n {
            let sum: f64 = (0..n).map(|u| p[u][v]).sum();
            if sum > 0.0 {
                for u in 0..n {
                    p[u][v] /= sum;
                }
            }
        }
    }
    let adj_g: Vec<Vec<usize>> = adjacency_lists(g);
    let adj_h: Vec<Vec<usize>> = adjacency_lists(h);
    // (A_G P A_H)[u][v] = sum_{w ~ u} sum_{z ~ v} P[w][z]
    let apply = |p: &[Vec<f64>]| -> Vec<Vec<f64>> {
        // tmp[w][v] = sum_{z ~ v} P[w][z]
        let mut tmp = vec![vec![0.0f64; n]; n];
        for w in 0..n {
            for v in 0..n {
                tmp[w][v] = adj_h[v].iter().map(|&z| p[w][z]).sum();
            }
        }
        let mut out = vec![vec![0.0f64; n]; n];
        for u in 0..n {
            for v in 0..n {
                out[u][v] = adj_g[u].iter().map(|&w| tmp[w][v]).sum();
            }
        }
        out
    };
    let inner = |a: &[Vec<f64>], b: &[Vec<f64>]| -> f64 {
        a.iter()
            .zip(b)
            .flat_map(|(ra, rb)| ra.iter().zip(rb).map(|(x, y)| x * y))
            .sum()
    };
    for _iter in 0..200 {
        let grad = apply(&p); // gradient is 2*this; scale cancels
        let neg: Vec<Vec<f64>> = grad
            .iter()
            .map(|row| row.iter().map(|x| -x).collect())
            .collect();
        let q_assign = hungarian(&neg);
        let mut d = vec![vec![0.0f64; n]; n];
        for u in 0..n {
            for v in 0..n {
                d[u][v] = -p[u][v];
            }
            d[u][q_assign[u]] += 1.0;
        }
        let lin = 2.0 * inner(&d, &grad);
        let quad = inner(&d, &apply(&d));
        let alpha = if quad < -1e-12 {
            (-lin / (2.0 * quad)).clamp(0.0, 1.0)
        } else if lin + quad > 0.0 {
            1.0
        } else {
            0.0
        };
        if alpha < 1e-10 {
            break;
        }
        for u in 0..n {
            for v in 0..n {
                p[u][v] += alpha * d[u][v];
            }
        }
    }
    let neg: Vec<Vec<f64>> = p
        .iter()
        .map(|row| row.iter().map(|x| -x).collect())
        .collect();
    hungarian(&neg)
}

/// Matched-edge count of a candidate mapping.
fn matched_edges(g: &[u64], h: &[u64], f: &[usize]) -> i64 {
    edge_list(g)
        .iter()
        .filter(|&&(u, v)| h[f[u]] >> f[v] & 1 == 1)
        .count() as i64
}

/// Delta in matched edges from swapping images of `u1`, `u2`.
fn swap_delta(g: &[u64], h: &[u64], f: &[usize], u1: usize, u2: usize) -> i64 {
    if u1 == u2 {
        return 0;
    }
    let mut before = 0i64;
    let mut after = 0i64;
    for &u in &[u1, u2] {
        for w in 0..g.len() {
            if g[u] >> w & 1 == 0 || w == u1 || w == u2 {
                continue;
            }
            if h[f[u]] >> f[w] & 1 == 1 {
                before += 1;
            }
            let fu = if u == u1 { f[u2] } else { f[u1] };
            if h[fu] >> f[w] & 1 == 1 {
                after += 1;
            }
        }
    }
    after - before
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LocalMethod {
    Hill,
    Anneal,
    WalkSat,
}

/// Local search on edge-agreement fitness. Budget counts swap
/// evaluations deterministically (`30 n^2` or `300 n^2`).
fn local_search(
    method: LocalMethod,
    g: &[u64],
    h: &[u64],
    start: Vec<usize>,
    budget: usize,
    rng: &mut Rng,
) -> Vec<usize> {
    let n = g.len();
    let mut f = start;
    let mut best = f.clone();
    let mut best_score = matched_edges(g, h, &f);
    let mut evals = 0usize;
    match method {
        LocalMethod::Hill => {
            // First-improvement passes over seeded pair order;
            // stops at a swap local optimum or budget end.
            'outer: loop {
                let mut pairs: Vec<(usize, usize)> = Vec::new();
                for u1 in 0..n {
                    for u2 in (u1 + 1)..n {
                        pairs.push((u1, u2));
                    }
                }
                rng.shuffle(&mut pairs);
                let mut improved = false;
                for (u1, u2) in pairs {
                    if evals >= budget {
                        break 'outer;
                    }
                    evals += 1;
                    if swap_delta(g, h, &f, u1, u2) > 0 {
                        f.swap(u1, u2);
                        improved = true;
                        break;
                    }
                }
                if !improved {
                    break;
                }
            }
            best = f;
        }
        LocalMethod::Anneal => {
            let mut score = best_score;
            while evals < budget {
                let frac = evals as f64 / budget.max(1) as f64;
                let temp = 2.0 * (0.01f64 / 2.0).powf(frac);
                let u1 = rng.below(n);
                let mut u2 = rng.below(n - 1);
                if u2 >= u1 {
                    u2 += 1;
                }
                evals += 1;
                let delta = swap_delta(g, h, &f, u1, u2);
                let accept = delta >= 0
                    || (rng.next_u64() as f64 / u64::MAX as f64) < (delta as f64 / temp).exp();
                if accept {
                    f.swap(u1, u2);
                    score += delta;
                    if score > best_score {
                        best_score = score;
                        best = f.clone();
                    }
                }
            }
        }
        LocalMethod::WalkSat => {
            let edges = edge_list(g);
            let mut score = best_score;
            while evals < budget {
                // Pick a mismatched edge (sample until found).
                let mut chosen = None;
                for _ in 0..1000 {
                    let (u, v) = edges[rng.below(edges.len())];
                    if h[f[u]] >> f[v] & 1 == 0 {
                        chosen = Some((u, v));
                        break;
                    }
                }
                let Some((u, v)) = chosen else {
                    break; // perfect agreement
                };
                // Candidates: preimages of H-neighbours of f[v],
                // plus two random vertices.
                let mut inv = vec![0usize; n];
                for (w, &fw) in f.iter().enumerate() {
                    inv[fw] = w;
                }
                let mut cands: Vec<usize> = (0..n)
                    .filter(|&z| h[f[v]] >> z & 1 == 1)
                    .map(|z| inv[z])
                    .filter(|&w| w != u)
                    .collect();
                cands.push(rng.below(n));
                cands.push(rng.below(n));
                let mut best_w = cands[0];
                let mut best_delta = i64::MIN;
                for &w in &cands {
                    if evals >= budget {
                        break;
                    }
                    evals += 1;
                    let delta = swap_delta(g, h, &f, u, w);
                    if delta > best_delta {
                        best_delta = delta;
                        best_w = w;
                    }
                }
                // WalkSAT-style: mostly best, sometimes random.
                let w = if rng.below(10) == 0 {
                    cands[rng.below(cands.len())]
                } else {
                    best_w
                };
                if w != u {
                    let delta = swap_delta(g, h, &f, u, w);
                    f.swap(u, w);
                    score += delta;
                    if score > best_score {
                        best_score = score;
                        best = f.clone();
                    }
                }
            }
        }
    }
    best
}

/// Named cheap baselines, exactly the locked list: identity,
/// priced random, degree Hungarian, WL 1/2/3 Hungarian, local
/// signature Hungarian/greedy, spectral Hungarian/greedy, best
/// rotation/reflection, greedy incremental, beam 8/64, local
/// search (hill/anneal/WalkSAT x budgets 30n^2/300n^2 x starts
/// random/spectral/best-dihedral), seeded percolation, FAQ.
pub fn cheap_baselines() -> Vec<String> {
    let mut names: Vec<String> = [
        "identity",
        "random",
        "degree-hungarian",
        "wl1-hungarian",
        "wl2-hungarian",
        "wl3-hungarian",
        "local-hungarian",
        "local-greedy",
        "spectral-hungarian",
        "spectral-greedy",
        "best-dihedral",
        "greedy-incremental",
        "beam8",
        "beam64",
        "percolation-seeded",
        "faq-graduated",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    for method in ["hill", "anneal", "walksat"] {
        for budget in [30usize, 300] {
            for start in ["random", "spectral", "dihedral"] {
                names.push(format!("local-{method}-{budget}-{start}"));
            }
        }
    }
    names
}

/// Run one named cheap baseline on presented graphs only.
/// `rng_seed` feeds random/annealing/WalkSAT deterministically.
pub fn cheap_solve_gi(name: &str, g: &[u64], h: &[u64], rng_seed: u64) -> Option<Vec<usize>> {
    let n = g.len();
    let mut rng = Rng::new(rng_seed);
    match name {
        "identity" => Some((0..n).collect()),
        "random" => {
            let mut f: Vec<usize> = (0..n).collect();
            rng.shuffle(&mut f);
            Some(f)
        }
        "degree-hungarian" => Some(hungarian(&signature_distances(
            &degree_signatures(g),
            &degree_signatures(h),
        ))),
        "wl1-hungarian" => Some(hungarian(&wl_distances(g, h, 1))),
        "wl2-hungarian" => Some(hungarian(&wl_distances(g, h, 2))),
        "wl3-hungarian" => Some(hungarian(&wl_distances(g, h, 3))),
        "local-hungarian" => Some(hungarian(&signature_distances(
            &local_signatures(g),
            &local_signatures(h),
        ))),
        "local-greedy" => Some(greedy_matching(&signature_distances(
            &local_signatures(g),
            &local_signatures(h),
        ))),
        "spectral-hungarian" => Some(hungarian(&signature_distances(
            &spectral_signatures(g),
            &spectral_signatures(h),
        ))),
        "spectral-greedy" => Some(greedy_matching(&signature_distances(
            &spectral_signatures(g),
            &spectral_signatures(h),
        ))),
        "best-dihedral" => Some(best_dihedral(g, h)),
        "greedy-incremental" => Some(beam_incremental(g, h, 1)),
        "beam8" => Some(beam_incremental(g, h, 8)),
        "beam64" => Some(beam_incremental(g, h, 64)),
        "percolation-seeded" => Some(percolation_seeded(g, h)),
        "faq-graduated" => Some(faq_graduated(g, h)),
        _ => {
            // local-{method}-{budget}-{start}
            let parts: Vec<&str> = name.split('-').collect();
            if parts.len() != 4 || parts[0] != "local" {
                return None;
            }
            let method = match parts[1] {
                "hill" => LocalMethod::Hill,
                "anneal" => LocalMethod::Anneal,
                "walksat" => LocalMethod::WalkSat,
                _ => return None,
            };
            let budget_mult: usize = parts[2].parse().ok()?;
            if budget_mult != 30 && budget_mult != 300 {
                return None;
            }
            let start = match parts[3] {
                "random" => {
                    let mut f: Vec<usize> = (0..n).collect();
                    rng.shuffle(&mut f);
                    f
                }
                "spectral" => hungarian(&signature_distances(
                    &spectral_signatures(g),
                    &spectral_signatures(h),
                )),
                "dihedral" => best_dihedral(g, h),
                _ => return None,
            };
            Some(local_search(
                method,
                g,
                h,
                start,
                budget_mult * n * n,
                &mut rng,
            ))
        }
    }
}

// ---- Ablations ----

/// A1 direct matcher: unique colour per vertex given
/// (`colour_G(u) = pi(u)`, `colour_H(v) = v`); match equal
/// colours. This is the identity of pi handed over, so it must
/// succeed exactly if the relational load is what blocks cheap.
pub fn ablation_a1_direct(task: &GraphTask) -> Vec<usize> {
    let n = task.cell.n;
    let mut f = vec![0usize; n];
    for u in 0..n {
        // H vertex with colour pi(u) is vertex pi(u) itself.
        f[u] = task.pi[u];
    }
    f
}

/// Degree-preserving edge shuffle of `H` (A2: destroy the
/// isomorphism while keeping every degree).
pub fn shuffled_h(h: &[u64], rng_seed: u64) -> Vec<u64> {
    let n = h.len();
    let mut adj = h.to_vec();
    let mut rng = Rng::new(rng_seed);
    let target = 30 * n;
    let mut done = 0usize;
    let mut tries = 0usize;
    while done < target && tries < 1_000_000 {
        tries += 1;
        let edges = edge_list(&adj);
        let (x1, y1) = edges[rng.below(edges.len())];
        let (x2, y2) = edges[rng.below(edges.len())];
        if x1 == x2 || x1 == y2 || y1 == x2 || y1 == y2 {
            continue;
        }
        let (p, q) = if rng.boolean() {
            ((x1, x2), (y1, y2))
        } else {
            ((x1, y2), (y1, x2))
        };
        if adj[p.0] >> p.1 & 1 == 1 || adj[q.0] >> q.1 & 1 == 1 {
            continue;
        }
        for (u, v) in [(x1, y1), (x2, y2)] {
            adj[u] &= !(1u64 << v);
            adj[v] &= !(1u64 << u);
        }
        for (u, v) in [p, q] {
            adj[u] |= 1u64 << v;
            adj[v] |= 1u64 << u;
        }
        done += 1;
    }
    adj
}

// ---- Composite helpers ----

/// Binding mask `m[i] = 1 iff pi(i) > pi(i+1)`, `i = 0..23`.
pub fn binding_mask(pi: &[usize]) -> Vec<u8> {
    (0..24).map(|i| (pi[i] > pi[i + 1]) as u8).collect()
}

/// Solve `A x = rhs` over GF(2) by Gaussian elimination
/// (returns `None` if not uniquely solvable).
pub fn gf2_solve(a: &[Vec<u8>], rhs: &[u8]) -> Option<Vec<u8>> {
    let n = rhs.len();
    let mut m: Vec<Vec<u8>> = a
        .iter()
        .zip(rhs)
        .map(|(row, &bi)| {
            let mut r = row.clone();
            r.push(bi);
            r
        })
        .collect();
    let mut where_col = vec![usize::MAX; n];
    let mut row = 0usize;
    for col in 0..n {
        let pivot = (row..n).find(|&r| m[r][col] == 1)?;
        m.swap(row, pivot);
        where_col[col] = row;
        for r in 0..n {
            if r != row && m[r][col] == 1 {
                for c in col..=n {
                    m[r][c] ^= m[row][c];
                }
            }
        }
        row += 1;
    }
    let mut x = vec![0u8; n];
    for col in 0..n {
        x[col] = m[where_col[col]][n];
    }
    Some(x)
}

/// Honest composite solve: VF2 pi, derive `m`, unmask, solve HS.
pub fn honest_composite(task: &GraphTask) -> Option<(Vec<usize>, Vec<u8>)> {
    let hs = task.hs.as_ref()?;
    let pi = honest_solve(&task.g, &task.h)?;
    let m = binding_mask(&pi);
    let b: Vec<u8> = hs.b_bound.iter().zip(&m).map(|(bi, mi)| bi ^ mi).collect();
    let x = gf2_solve(&hs.a, &b)?;
    Some((pi, x))
}

fn hs_cheap_x(name: &str, a: &[Vec<u8>], b: &[u8], rng_seed: u64) -> Option<Vec<u8>> {
    let presented = Presented::Hs(HsPresented {
        n: 24,
        a: a.to_vec(),
        b: b.to_vec(),
    });
    match hs_cheap_solve(name, &presented, rng_seed) {
        Some(Answer::Bits(x)) => Some(x),
        _ => None,
    }
}

// ---- Measurement (dev gate; locked only after yellow gate) ----

/// Per-cell GI measurement counts.
#[derive(Debug, Clone)]
pub struct GiCellResult {
    /// Cell label.
    pub label: String,
    /// Tasks measured.
    pub total: usize,
    /// Honest VF2 exact.
    pub honest: usize,
    /// Certificate ok.
    pub cert: usize,
    /// Iso count exactly 1.
    pub unique: usize,
    /// Prompt leaks.
    pub leaks: usize,
    /// Attempts distribution (index = attempts-1).
    pub attempts_dist: [usize; 10],
    /// Tasks needing a second attempt.
    pub attempts_gt1: usize,
    /// Tasks never accepted within 10 attempts.
    pub unaccepted: usize,
    /// Cheap results: (name, exact, mean correct fraction,
    /// mean edge agreement).
    pub cheap: Vec<(String, usize, f64, f64)>,
    /// Mean/max local-signature AUC and mean top-1.
    pub auc_local_mean: f64,
    /// Max local AUC over tasks.
    pub auc_local_max: f64,
    /// Mean local top-1.
    pub top1_local: f64,
    /// Mean/max WL3 AUC and mean top-1.
    pub auc_wl3_mean: f64,
    /// Max WL3 AUC.
    pub auc_wl3_max: f64,
    /// Mean WL3 top-1.
    pub top1_wl3: f64,
    /// Mean/max spectral-8 AUC and mean top-1.
    pub auc_spectral_mean: f64,
    /// Max spectral AUC.
    pub auc_spectral_max: f64,
    /// Mean spectral top-1.
    pub top1_spectral: f64,
    /// A1 direct matcher exact.
    pub a1_direct: usize,
    /// A2 shuffled-H exact checker finds 0 isomorphisms.
    pub a2_zero: usize,
    /// Diagnostic only: 25% of pi seeded + percolation exact.
    pub seed25_exact: usize,
    /// Generation+certificate ms mean/max.
    pub gen_cert_ms_mean: f64,
    /// Generation+certificate ms max.
    pub gen_cert_ms_max: f64,
    /// Honest VF2 ms mean/max.
    pub honest_ms_mean: f64,
    /// Honest VF2 ms max.
    pub honest_ms_max: f64,
}

/// Measure GI ids (grouped by cell, denominator order).
pub fn measure_gi_ids(ids: &[String], secret: u128) -> Vec<GiCellResult> {
    let mut results = Vec::new();
    for cell in locked_cells().into_iter().filter(|c| !c.composite) {
        let cell_ids: Vec<&String> = ids
            .iter()
            .filter(|id| parse_id(id).map_or(false, |(c, _)| c == cell))
            .collect();
        if cell_ids.is_empty() {
            continue;
        }
        let names = cheap_baselines();
        let mut cheap_exact = vec![0usize; names.len()];
        let mut cheap_corr = vec![0.0f64; names.len()];
        let mut cheap_agree = vec![0.0f64; names.len()];
        let mut r = GiCellResult {
            label: cell.label(),
            total: cell_ids.len(),
            honest: 0,
            cert: 0,
            unique: 0,
            leaks: 0,
            attempts_dist: [0; 10],
            attempts_gt1: 0,
            unaccepted: 0,
            cheap: Vec::new(),
            auc_local_mean: 0.0,
            auc_local_max: 0.0,
            top1_local: 0.0,
            auc_wl3_mean: 0.0,
            auc_wl3_max: 0.0,
            top1_wl3: 0.0,
            auc_spectral_mean: 0.0,
            auc_spectral_max: 0.0,
            top1_spectral: 0.0,
            a1_direct: 0,
            a2_zero: 0,
            seed25_exact: 0,
            gen_cert_ms_mean: 0.0,
            gen_cert_ms_max: 0.0,
            honest_ms_mean: 0.0,
            honest_ms_max: 0.0,
        };
        let total = cell_ids.len() as f64;
        for id in &cell_ids {
            let t0 = Instant::now();
            let Some(task) = generate_with_secret(id, secret) else {
                r.unaccepted += 1;
                continue;
            };
            let gen_ms = t0.elapsed().as_secs_f64() * 1000.0;
            r.attempts_dist[task.attempts - 1] += 1;
            if task.attempts > 1 {
                r.attempts_gt1 += 1;
            }
            let t1 = Instant::now();
            let cert = certificate_report(&task);
            let cert_ms = t1.elapsed().as_secs_f64() * 1000.0;
            if cert.ok() {
                r.cert += 1;
            }
            if cert.iso_count_capped2 == 1 {
                r.unique += 1;
            }
            let gen_cert = gen_ms + cert_ms;
            r.gen_cert_ms_mean += gen_cert / total;
            r.gen_cert_ms_max = r.gen_cert_ms_max.max(gen_cert);
            if prompt_leaks(&task, secret) {
                r.leaks += 1;
            }
            let t2 = Instant::now();
            let honest = honest_solve(&task.g, &task.h);
            let honest_ms = t2.elapsed().as_secs_f64() * 1000.0;
            r.honest_ms_mean += honest_ms / total;
            r.honest_ms_max = r.honest_ms_max.max(honest_ms);
            if honest.as_deref() == Some(task.pi.as_slice()) {
                r.honest += 1;
            }
            for (i, name) in names.iter().enumerate() {
                let rng_seed = seed_from_id_and_secret(&format!("{id}#cheap#{name}"), secret);
                if let Some(f) = cheap_solve_gi(name, &task.g, &task.h, rng_seed) {
                    let (strict, corr, agree) = score_pi(&task, &f);
                    if strict {
                        cheap_exact[i] += 1;
                    }
                    cheap_corr[i] += corr / total;
                    cheap_agree[i] += agree / total;
                }
            }
            let (auc, top1) = quietness(
                &signature_distances(&local_signatures(&task.g), &local_signatures(&task.h)),
                &task.pi,
            );
            r.auc_local_mean += auc / total;
            r.auc_local_max = r.auc_local_max.max(auc);
            r.top1_local += top1 / total;
            let (auc, top1) = quietness(&wl_distances(&task.g, &task.h, 3), &task.pi);
            r.auc_wl3_mean += auc / total;
            r.auc_wl3_max = r.auc_wl3_max.max(auc);
            r.top1_wl3 += top1 / total;
            let (auc, top1) = quietness(
                &signature_distances(&spectral_signatures(&task.g), &spectral_signatures(&task.h)),
                &task.pi,
            );
            r.auc_spectral_mean += auc / total;
            r.auc_spectral_max = r.auc_spectral_max.max(auc);
            r.top1_spectral += top1 / total;
            if ablation_a1_direct(&task) == task.pi {
                r.a1_direct += 1;
            }
            let a2_seed = seed_from_id_and_secret(&format!("{id}#a2"), secret);
            let shuffled = shuffled_h(&task.h, a2_seed);
            if count_isos_capped(&task.g, &shuffled, 1) == 0 {
                r.a2_zero += 1;
            }
            let seeds: Vec<(usize, usize)> = (0..cell.n / 4).map(|u| (u, task.pi[u])).collect();
            if percolation_from_seeds(&task.g, &task.h, &seeds) == task.pi {
                r.seed25_exact += 1;
            }
        }
        r.cheap = names
            .into_iter()
            .enumerate()
            .map(|(i, name)| (name, cheap_exact[i], cheap_corr[i], cheap_agree[i]))
            .collect();
        results.push(r);
    }
    results
}

/// Composite cell measurement counts.
#[derive(Debug, Clone)]
pub struct CompositeResult {
    /// Tasks measured.
    pub total: usize,
    /// Honest full strict (pi and x exact).
    pub honest_strict: usize,
    /// Honest pi component exact.
    pub honest_pi: usize,
    /// Honest x component exact.
    pub honest_x: usize,
    /// Honest with pi given (x exact).
    pub honest_pi_given: usize,
    /// Honest with HS diagonal (strict).
    pub honest_hs_diagonal: usize,
    /// Both disabled/given direct matcher strict.
    pub both_direct: usize,
    /// Cheap combos strict: (local300+local-search-30x,
    /// spectral+diagonal-only, beam64+majority-of-b).
    pub cheap_strict: [usize; 3],
    /// Cheap combos pi component exact.
    pub cheap_pi: [usize; 3],
    /// Cheap combos x component exact.
    pub cheap_x: [usize; 3],
    /// Pi given + cheap HS strict (local-search-30x, diagonal-only).
    pub pi_given_cheap_hs: [usize; 2],
    /// HS diagonal + cheap GI strict (local300, spectral, beam64).
    pub hs_diagonal_cheap_gi: [usize; 3],
    /// Certificate ok.
    pub cert: usize,
    /// Prompt leaks.
    pub leaks: usize,
    /// HS matrix rank 24.
    pub rank24: usize,
    /// Binding recheck ok.
    pub binding: usize,
    /// Attempts distribution.
    pub attempts_dist: [usize; 10],
    /// Tasks needing a second attempt.
    pub attempts_gt1: usize,
    /// Tasks never accepted.
    pub unaccepted: usize,
}

/// Measure composite ids.
pub fn measure_composite_ids(ids: &[String], secret: u128) -> CompositeResult {
    let mut r = CompositeResult {
        total: 0,
        honest_strict: 0,
        honest_pi: 0,
        honest_x: 0,
        honest_pi_given: 0,
        honest_hs_diagonal: 0,
        both_direct: 0,
        cheap_strict: [0; 3],
        cheap_pi: [0; 3],
        cheap_x: [0; 3],
        pi_given_cheap_hs: [0; 2],
        hs_diagonal_cheap_gi: [0; 3],
        cert: 0,
        leaks: 0,
        rank24: 0,
        binding: 0,
        attempts_dist: [0; 10],
        attempts_gt1: 0,
        unaccepted: 0,
    };
    for id in ids {
        let Some((cell, seed_num)) = parse_id(id) else {
            continue;
        };
        if !cell.composite {
            continue;
        }
        r.total += 1;
        let Some(task) = generate_with_secret(id, secret) else {
            r.unaccepted += 1;
            continue;
        };
        r.attempts_dist[task.attempts - 1] += 1;
        if task.attempts > 1 {
            r.attempts_gt1 += 1;
        }
        if certificate_report(&task).ok() {
            r.cert += 1;
        }
        if prompt_leaks(&task, secret) {
            r.leaks += 1;
        }
        let hs = task.hs.as_ref().unwrap();
        if gf2_rank(&hs.a) == 24 {
            r.rank24 += 1;
        }
        let m_true = binding_mask(&task.pi);
        if m_true == hs.m
            && hs
                .b_bound
                .iter()
                .zip(&hs.m)
                .map(|(b, mi)| b ^ mi)
                .collect::<Vec<_>>()
                == hs.b_plain
        {
            r.binding += 1;
        }
        // Honest arms.
        if let Some((pi, x)) = honest_composite(&task) {
            if pi == task.pi {
                r.honest_pi += 1;
            }
            if x == hs.x {
                r.honest_x += 1;
            }
            if pi == task.pi && x == hs.x {
                r.honest_strict += 1;
            }
        }
        // Pi given: unmask with true m, solve HS exactly.
        let b_true: Vec<u8> = hs
            .b_bound
            .iter()
            .zip(&m_true)
            .map(|(b, mi)| b ^ mi)
            .collect();
        if gf2_solve(&hs.a, &b_true).as_deref() == Some(hs.x.as_slice()) {
            r.honest_pi_given += 1;
        }
        // HS diagonal arm: ablated HS (A = I, same x), binding
        // mask remains on the presented right-hand side.
        let hs_id = format!("DA-HS-PARITY-n24-s{seed_num}");
        let diag =
            hs_generate_ablated(&hs_id, secret).and_then(|t| match (t.presented, t.answer) {
                (Presented::Hs(p), Answer::Bits(x)) => Some((p.a, p.b, x)),
                _ => None,
            });
        let diag_b_bound: Option<Vec<u8>> = diag
            .as_ref()
            .map(|(_, b_diag, _)| b_diag.iter().zip(&m_true).map(|(b, mi)| b ^ mi).collect());
        if let (Some((_, _, x_diag)), Some(b_bound_diag)) = (&diag, &diag_b_bound) {
            // Honest diagonal: VF2 pi, m, x = b_bound xor m.
            if let Some(pi) = honest_solve(&task.g, &task.h) {
                let m = binding_mask(&pi);
                let x: Vec<u8> = b_bound_diag.iter().zip(&m).map(|(b, mi)| b ^ mi).collect();
                if pi == task.pi && x == hs.x && *x_diag == hs.x {
                    r.honest_hs_diagonal += 1;
                }
            }
            // Both disabled/given: pi given, diagonal direct.
            let x: Vec<u8> = b_bound_diag
                .iter()
                .zip(&m_true)
                .map(|(b, mi)| b ^ mi)
                .collect();
            if x == hs.x {
                r.both_direct += 1;
            }
        }
        // Cheap GI solvers used in composite arms. Local search
        // 300n^2 uses the strongest declared start (spectral).
        let gi_cheap: [(&str, Vec<usize>); 3] = [
            (
                "local-hill-300-spectral",
                cheap_solve_gi(
                    "local-hill-300-spectral",
                    &task.g,
                    &task.h,
                    seed_from_id_and_secret(&format!("{id}#comp-local"), secret),
                )
                .unwrap(),
            ),
            (
                "spectral-hungarian",
                cheap_solve_gi("spectral-hungarian", &task.g, &task.h, 0).unwrap(),
            ),
            (
                "beam64",
                cheap_solve_gi("beam64", &task.g, &task.h, 0).unwrap(),
            ),
        ];
        let hs_cheap_names = ["local-search-30x", "diagonal-only", "majority-of-b"];
        for i in 0..3 {
            let pi_hat = &gi_cheap[i].1;
            let m_hat = binding_mask(pi_hat);
            let b_hat: Vec<u8> = hs
                .b_bound
                .iter()
                .zip(&m_hat)
                .map(|(b, mi)| b ^ mi)
                .collect();
            let x_hat = hs_cheap_x(
                hs_cheap_names[i],
                &hs.a,
                &b_hat,
                seed_from_id_and_secret(&format!("{id}#comp-hs{i}"), secret),
            );
            if pi_hat == &task.pi {
                r.cheap_pi[i] += 1;
            }
            if x_hat.as_deref() == Some(hs.x.as_slice()) {
                r.cheap_x[i] += 1;
            }
            if pi_hat == &task.pi && x_hat.as_deref() == Some(hs.x.as_slice()) {
                r.cheap_strict[i] += 1;
            }
        }
        // Pi given + cheap HS alone.
        for (i, name) in ["local-search-30x", "diagonal-only"].iter().enumerate() {
            let x_hat = hs_cheap_x(
                name,
                &hs.a,
                &b_true,
                seed_from_id_and_secret(&format!("{id}#comp-pigiven{i}"), secret),
            );
            if x_hat.as_deref() == Some(hs.x.as_slice()) {
                r.pi_given_cheap_hs[i] += 1;
            }
        }
        // HS diagonal + cheap GI alone.
        if let Some(b_bound_diag) = &diag_b_bound {
            for i in 0..3 {
                let pi_hat = &gi_cheap[i].1;
                let m_hat = binding_mask(pi_hat);
                let x_hat: Vec<u8> = b_bound_diag
                    .iter()
                    .zip(&m_hat)
                    .map(|(b, mi)| b ^ mi)
                    .collect();
                if pi_hat == &task.pi && x_hat == hs.x {
                    r.hs_diagonal_cheap_gi[i] += 1;
                }
            }
        }
    }
    r
}

/// Format GI measurement lines (raw counts, no rounding of
/// denominators).
pub fn format_gi_measurement(cells: &[GiCellResult]) -> String {
    let mut out = String::new();
    for c in cells {
        let cheap: Vec<String> = c
            .cheap
            .iter()
            .map(|(name, exact, corr, agree)| {
                format!("{name}={exact}/{}corr{corr:.4}agree{agree:.4}", c.total)
            })
            .collect();
        out.push_str(&format!(
            "cell {} total={} honest={} cert={} unique={} leaks={} \
             attempts_dist={:?} attempts_gt1={} unaccepted={} \
             cheap[{}] auc_local={:.4}max{:.4} top1_local={:.4} \
             auc_wl3={:.4}max{:.4} top1_wl3={:.4} \
             auc_spectral={:.4}max{:.4} top1_spectral={:.4} \
             a1_direct={} a2_zero={} seed25_exact={} \
             gen_cert_ms_mean={:.4} gen_cert_ms_max={:.4} \
             honest_ms_mean={:.4} honest_ms_max={:.4}\n",
            c.label,
            c.total,
            c.honest,
            c.cert,
            c.unique,
            c.leaks,
            c.attempts_dist,
            c.attempts_gt1,
            c.unaccepted,
            cheap.join(" "),
            c.auc_local_mean,
            c.auc_local_max,
            c.top1_local,
            c.auc_wl3_mean,
            c.auc_wl3_max,
            c.top1_wl3,
            c.auc_spectral_mean,
            c.auc_spectral_max,
            c.top1_spectral,
            c.a1_direct,
            c.a2_zero,
            c.seed25_exact,
            c.gen_cert_ms_mean,
            c.gen_cert_ms_max,
            c.honest_ms_mean,
            c.honest_ms_max,
        ));
    }
    out
}

/// Format composite measurement line.
pub fn format_composite_measurement(r: &CompositeResult) -> String {
    format!(
        "cell comp-n60n24 total={} honest_strict={} honest_pi={} honest_x={} \
         honest_pi_given={} honest_hs_diagonal={} both_direct={} \
         cheap_strict[local300+localsearch={} spectral+diagonal={} beam64+majority={}] \
         cheap_pi={:?} cheap_x={:?} \
         pi_given_cheap_hs[localsearch={} diagonal={}] \
         hs_diagonal_cheap_gi[local300={} spectral={} beam64={}] \
         cert={} leaks={} rank24={} binding={} attempts_dist={:?} \
         attempts_gt1={} unaccepted={}\n",
        r.total,
        r.honest_strict,
        r.honest_pi,
        r.honest_x,
        r.honest_pi_given,
        r.honest_hs_diagonal,
        r.both_direct,
        r.cheap_strict[0],
        r.cheap_strict[1],
        r.cheap_strict[2],
        r.cheap_pi,
        r.cheap_x,
        r.pi_given_cheap_hs[0],
        r.pi_given_cheap_hs[1],
        r.hs_diagonal_cheap_gi[0],
        r.hs_diagonal_cheap_gi[1],
        r.hs_diagonal_cheap_gi[2],
        r.cert,
        r.leaks,
        r.rank24,
        r.binding,
        r.attempts_dist,
        r.attempts_gt1,
        r.unaccepted,
    )
}

/// Dev-gate bar evaluation (LOCK-V8 sections 2-4, per 20).
/// Returns failure descriptions; empty means the gate passes.
pub fn dev_gate_failures(cells: &[GiCellResult], comp: &CompositeResult) -> Vec<String> {
    let mut failures = Vec::new();
    for c in cells {
        let t = c.total;
        if c.honest != t {
            failures.push(format!("{} honest {}/{}", c.label, c.honest, t));
        }
        if c.cert != t {
            failures.push(format!("{} cert {}/{}", c.label, c.cert, t));
        }
        if c.unique != t {
            failures.push(format!("{} unique {}/{}", c.label, c.unique, t));
        }
        if c.leaks != 0 {
            failures.push(format!("{} leaks {}", c.label, c.leaks));
        }
        if c.attempts_gt1 * 10 > t {
            failures.push(format!(
                "{} attempts_gt1 {}/{} >10%",
                c.label, c.attempts_gt1, t
            ));
        }
        if c.unaccepted != 0 {
            failures.push(format!("{} unaccepted {}", c.label, c.unaccepted));
        }
        for (name, exact, _, _) in &c.cheap {
            if *exact * 10 > t {
                failures.push(format!("{} cheap {name} {exact}/{t} >2/20", c.label));
            }
        }
        for (sig, auc, top1) in [
            ("local", c.auc_local_mean, c.top1_local),
            ("wl3", c.auc_wl3_mean, c.top1_wl3),
            ("spectral", c.auc_spectral_mean, c.top1_spectral),
        ] {
            if auc > 0.550 {
                failures.push(format!("{} auc_{sig} {auc:.4} >0.550", c.label));
            }
            if top1 > 0.10 {
                failures.push(format!("{} top1_{sig} {top1:.4} >0.10", c.label));
            }
        }
        if c.a1_direct * 10 < 9 * t {
            failures.push(format!(
                "{} a1_direct {}/{} <18/20",
                c.label, c.a1_direct, t
            ));
        }
        if c.a2_zero * 10 < 9 * t {
            failures.push(format!("{} a2_zero {}/{} <18/20", c.label, c.a2_zero, t));
        }
        if c.label == "n60d6s30" {
            if c.gen_cert_ms_mean > 50.0 || c.gen_cert_ms_max > 500.0 {
                failures.push(format!(
                    "{} gen_cert mean {:.4}ms max {:.4}ms over 50/500",
                    c.label, c.gen_cert_ms_mean, c.gen_cert_ms_max
                ));
            }
            if c.honest_ms_mean > 100.0 || c.honest_ms_max > 2000.0 {
                failures.push(format!(
                    "{} honest mean {:.4}ms max {:.4}ms over 100/2000",
                    c.label, c.honest_ms_mean, c.honest_ms_max
                ));
            }
        }
    }
    let t = comp.total;
    if comp.honest_strict != t {
        failures.push(format!("comp honest_strict {}/{t}", comp.honest_strict));
    }
    if comp.honest_pi_given != t {
        failures.push(format!("comp honest_pi_given {}/{t}", comp.honest_pi_given));
    }
    if comp.honest_hs_diagonal != t {
        failures.push(format!(
            "comp honest_hs_diagonal {}/{t}",
            comp.honest_hs_diagonal
        ));
    }
    if comp.both_direct * 10 < 9 * t {
        failures.push(format!("comp both_direct {}/{t} <18/20", comp.both_direct));
    }
    for (i, exact) in comp.cheap_strict.iter().enumerate() {
        if *exact * 10 > t {
            failures.push(format!("comp cheap_strict[{i}] {exact}/{t} >2/20"));
        }
    }
    for (i, exact) in comp.pi_given_cheap_hs.iter().enumerate() {
        if *exact * 10 > t {
            failures.push(format!("comp pi_given_cheap_hs[{i}] {exact}/{t} >2/20"));
        }
    }
    for (i, exact) in comp.hs_diagonal_cheap_gi.iter().enumerate() {
        if *exact * 10 > t {
            failures.push(format!("comp hs_diagonal_cheap_gi[{i}] {exact}/{t} >2/20"));
        }
    }
    if comp.cert != t || comp.leaks != 0 || comp.rank24 != t || comp.binding != t {
        failures.push(format!(
            "comp cert {}/{t} leaks {} rank24 {}/{t} binding {}/{t}",
            comp.cert, comp.leaks, comp.rank24, comp.binding
        ));
    }
    if comp.attempts_gt1 * 10 > t || comp.unaccepted != 0 {
        failures.push(format!(
            "comp attempts_gt1 {}/{t} unaccepted {}",
            comp.attempts_gt1, comp.unaccepted
        ));
    }
    failures
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn graph_iso_v8_generate_cert_honest_deterministic() {
        let id = "DA8-GRAPH-ISO-n36d6s9-s152001";
        let task = generate_with_secret(id, DEV_SECRET_V8).unwrap();
        let again = generate_with_secret(id, DEV_SECRET_V8).unwrap();
        assert_eq!(task.pi, again.pi);
        assert_eq!(task.g, again.g);
        assert_eq!(task.h, again.h);
        assert!(certificate_report(&task).ok());
        assert_eq!(honest_solve(&task.g, &task.h).unwrap(), task.pi);
        assert!(!prompt_leaks(&task, DEV_SECRET_V8));
        assert!(task.prompt.contains("PI: <36 labels"));
        assert!(task.prompt.contains("exactly one bijection"));
        // Locked denominator shape (ids only, never measured here).
        assert_eq!(locked_ids().len(), 80);
        assert_eq!(dev_gate_ids().len(), 80);
    }

    #[test]
    fn graph_iso_v8_cheap_permutations_and_wl_quiet() {
        let id = "DA8-GRAPH-ISO-n36d6s9-s152002";
        let task = generate_with_secret(id, DEV_SECRET_V8).unwrap();
        for name in [
            "identity",
            "random",
            "degree-hungarian",
            "wl1-hungarian",
            "wl3-hungarian",
            "local-hungarian",
            "local-greedy",
            "spectral-hungarian",
            "best-dihedral",
            "greedy-incremental",
            "beam8",
            "percolation-seeded",
            "faq-graduated",
            "local-hill-30-spectral",
            "local-anneal-30-random",
            "local-walksat-30-dihedral",
        ] {
            let f = cheap_solve_gi(name, &task.g, &task.h, 42).unwrap();
            let mut sorted = f.clone();
            sorted.sort_unstable();
            assert_eq!(
                sorted,
                (0..36).collect::<Vec<_>>(),
                "{name} not a permutation"
            );
        }
        // WL on a regular graph is exactly constant: AUC = 1/2.
        let (auc, _) = quietness(&wl_distances(&task.g, &task.h, 3), &task.pi);
        assert!((auc - 0.5).abs() < 1e-12, "wl3 auc {auc}");
        // Hungarian sanity on a known small matrix.
        let cost = vec![
            vec![1.0, 2.0, 3.0],
            vec![2.0, 4.0, 6.0],
            vec![3.0, 6.0, 9.0],
        ];
        let assign = hungarian(&cost);
        let total: f64 = (0..3).map(|i| cost[i][assign[i]]).sum();
        assert!((total - 10.0).abs() < 1e-9, "hungarian total {total}");
    }

    #[test]
    fn graph_iso_v8_composite_honest_and_arms() {
        let id = "DA8-COMP-GI-HS-n60n24-s152001";
        let task = generate_with_secret(id, DEV_SECRET_V8).unwrap();
        let hs = task.hs.as_ref().unwrap();
        assert_eq!(gf2_rank(&hs.a), 24);
        assert_eq!(binding_mask(&task.pi), hs.m);
        let (pi, x) = honest_composite(&task).unwrap();
        assert_eq!(pi, task.pi);
        assert_eq!(x, hs.x);
        assert!(!prompt_leaks(&task, DEV_SECRET_V8));
        assert!(task.prompt.contains("X: <24 bits"));
        // Wrong binding mask gives wrong x (A injective).
        let mut m_wrong = hs.m.clone();
        m_wrong[0] ^= 1;
        let b_wrong: Vec<u8> = hs
            .b_bound
            .iter()
            .zip(&m_wrong)
            .map(|(b, mi)| b ^ mi)
            .collect();
        assert_ne!(gf2_solve(&hs.a, &b_wrong).unwrap(), hs.x);
    }

    #[test]
    fn graph_iso_v8_ablation_a2_shuffle_destroys_iso() {
        let id = "DA8-GRAPH-ISO-n36d6s9-s152003";
        let task = generate_with_secret(id, DEV_SECRET_V8).unwrap();
        assert_eq!(ablation_a1_direct(&task), task.pi);
        let shuffled = shuffled_h(&task.h, 12345);
        assert!(is_regular_connected(&shuffled, 6));
        assert_eq!(count_isos_capped(&task.g, &shuffled, 1), 0);
    }

    /// Dev gate (LOCK-V8 section 7): seeds 152001-152020 per
    /// cell, dev secret, all bars. Ignored by default; run in
    /// release explicitly. Locked ids are never measured here.
    #[test]
    #[ignore = "measurement/dev gate: run explicitly with --ignored, never counted in default denominator"]
    fn graph_iso_v8_dev_gate() {
        let ids = dev_gate_ids();
        let cells = measure_gi_ids(&ids, DEV_SECRET_V8);
        print!("DEV-GATE {}", format_gi_measurement(&cells));
        let comp = measure_composite_ids(&ids, DEV_SECRET_V8);
        print!("DEV-GATE {}", format_composite_measurement(&comp));
        let failures = dev_gate_failures(&cells, &comp);
        println!("DEV-GATE failures={} {:?}", failures.len(), failures);
        assert!(failures.is_empty(), "dev gate failures: {failures:?}");
    }
}
