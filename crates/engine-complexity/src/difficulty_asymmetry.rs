//! Difficulty asymmetry v2 (diagnostic only): three planted
//! families whose generator holds a witness the solver does not.
//!
//! * `HS-PARITY` — secret `x`, invertible `A` over GF(2) built
//!   by elementary row operations from the identity
//!   (invertibility by construction, mirrored in Lean),
//!   equations `A x = b`. Loads global coupling.
//! * `PERM-REL` — planted order, shuffled successor pairs + start.
//!   Loads relational chaining / state tracking. (Reverse
//!   walking from the end is the honest solver here, not a cheap
//!   baseline; that is declared, not hidden.)
//! * `PLAN-IRREV` — one planted start-to-goal path through `L`
//!   layers of width 3. Two decoy chains trap the two greedy
//!   directions: a forward chain reachable from START that dies
//!   at SINK, and a backward chain that reaches GOAL (with decoy
//!   edges into the planted path) but is unreachable from START.
//!   In/out-degree targets are assigned per node independently
//!   of role and realised by seeded local repair, so degree
//!   statistics are quiet by construction and measured, not
//!   assumed. Padding edges may skip or go backward between
//!   layers; the answer path visits
//!   exactly one node per layer in order. This is a bidirectional
//!   sequencing load, declared as such.
//!
//! SECRET SEED. Issuance must use [`generate_with_secret`] with
//! a large secret (`u128`) mixed into every task derivation;
//! the secret never appears in the prompt or id. The plain
//! [`generate`] is diagnostic only (deterministic from the id,
//! dictionary-reversible) and must never be used for issuance
//! or model measurement. Locked/fresh measurement ids are
//! fixtures and are never issued to a model.
//!
//! HONEST BOUNDARY. Computational hardness is not AI difficulty.
//! All three families have polynomial honest solvers (Gaussian
//! elimination, chain following, reverse reachability); nothing
//! here proves a language model will fail, and success would not
//! prove general capability (hH stays unproven). The unconditional
//! bounds in `lean/DifficultyAsymmetry.lean` bind only restricted
//! solvers (equation-omitting, bounded reachable-depth chaining,
//! h-local lookahead) plus guessing; they do NOT bind a
//! full-prompt LLM with chain-of-thought. Small sizes have small
//! answer spaces (HS n=8: 256 secrets against a 240-evaluation
//! local-search budget), so generate-and-test/enumeration at the
//! smallest size is not priced by the named-cheap bars and is
//! declared, not hidden. These families are diagnostic until
//! separately admitted; the headline stays refused
//! (memorization ruler pass 0/11, fail 11/11) regardless.
//!
//! Fairness: every prompt fully specifies the task, the exact
//! answer skeleton and scorer strictness; no seed, task id or
//! secret appears in a prompt (checked mechanically); the ideal
//! is unique by construction and the certificate is rechecked by
//! [`verify_certificate`] (a flag is not evidence).

use std::collections::{HashMap, HashSet};
use std::time::Instant;

/// The three planted families of the locked round (v2).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Family {
    /// Parity equations over GF(2) with a planted secret.
    HsParity,
    /// Successor pairs of a planted permutation order.
    PermRel,
    /// One planted path through layered decoy graph.
    PlanIrrev,
}

impl Family {
    /// Locked family name as used in task ids.
    pub fn name(self) -> &'static str {
        match self {
            Family::HsParity => "HS-PARITY",
            Family::PermRel => "PERM-REL",
            Family::PlanIrrev => "PLAN-IRREV",
        }
    }

    /// Locked sizes for this family (n for HS/PERM, L for PLAN).
    pub fn sizes(self) -> [usize; 3] {
        match self {
            Family::HsParity | Family::PermRel => [8, 16, 24],
            Family::PlanIrrev => [6, 10, 14],
        }
    }
}

/// The locked denominator: 180 ids = 3 families x 3 sizes x 20
/// seeds (001-020), exactly as locked before measurement.
pub fn locked_ids() -> Vec<String> {
    let mut ids = Vec::with_capacity(180);
    for family in [Family::HsParity, Family::PermRel, Family::PlanIrrev] {
        for size in family.sizes() {
            for seed in 1..=20usize {
                ids.push(format!("DA-{}-n{}-s{:03}", family.name(), size, seed));
            }
        }
    }
    ids
}

/// Fresh held-out-style denominator (amendment): 120 ids =
/// 6 cells x 20 seeds (11001-11020), reported separately from
/// the locked 180, never summed into one claim.
pub fn fresh_ids() -> Vec<String> {
    let mut ids = Vec::with_capacity(120);
    for (family, sizes) in [
        (Family::HsParity, [12usize, 20]),
        (Family::PermRel, [12, 20]),
        (Family::PlanIrrev, [8, 12]),
    ] {
        for size in sizes {
            for seed in 11001..=11020usize {
                ids.push(format!("DA2-{}-n{}-s{}", family.name(), size, seed));
            }
        }
    }
    ids
}

/// Fixed diagnostic secret for locked/fresh measurement
/// fixtures only. It is published in the fingerprint, so it
/// protects nothing; real issuance supplies its own secret
/// through [`generate_with_secret`] and never reuses this one.
pub const MEASUREMENT_TEST_SECRET: u128 = 0xDA2_2026_1228_5EED_0001_0002_0003_0004;

/// Seed derivation (part of the measurement fingerprint): FNV-1a
/// 64 over the id bytes, then a splitmix64 finalizer. The id and
/// the seed never appear in a prompt.
pub fn seed_from_id(id: &str) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in id.bytes() {
        h ^= byte as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    splitmix64(&mut h)
}

/// Secret-mixed seed derivation for issuance: the id hash and
/// both halves of the `u128` secret are folded through
/// splitmix64 with domain-separation constants, so enumerating
/// ids (or small secrets) without the secret does not reproduce
/// an issued prompt. The secret itself is never rendered.
pub fn seed_from_id_and_secret(id: &str, secret: u128) -> u64 {
    let mut h = seed_from_id(id) ^ 0xDA2_5EC2_E700_0001u64;
    h ^= splitmix64(&mut ((secret as u64) ^ 0xA076_1D64_78BD_642F));
    h = splitmix64(&mut h);
    h ^= splitmix64(&mut (((secret >> 64) as u64) ^ 0xE703_7ED1_A0B4_28DB));
    splitmix64(&mut h)
}

fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Deterministic seeded RNG (splitmix64 stream). Std only.
#[derive(Debug, Clone)]
pub struct Rng {
    state: u64,
}

impl Rng {
    /// New RNG from a raw seed.
    pub fn new(seed: u64) -> Self {
        Rng { state: seed }
    }

    /// Next 64 random bits.
    pub fn next_u64(&mut self) -> u64 {
        splitmix64(&mut self.state)
    }

    /// Uniform value in `0..n` (rejection-free modulo; n is tiny
    /// here and the bias is below 2^-60, declared not hidden).
    pub fn below(&mut self, n: usize) -> usize {
        (self.next_u64() % n as u64) as usize
    }

    /// Uniform boolean.
    pub fn boolean(&mut self) -> bool {
        self.next_u64() & 1 == 1
    }

    /// In-place Fisher-Yates shuffle.
    pub fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            let j = self.below(i + 1);
            items.swap(i, j);
        }
    }
}

/// Presented HS-PARITY instance: equations `a x = b` over GF(2),
/// rows in presented order. The secret is not here.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HsPresented {
    /// Number of variables / equations.
    pub n: usize,
    /// Coefficient matrix, `a[row][var]` in {0,1}.
    pub a: Vec<Vec<u8>>,
    /// Right-hand sides, one per row.
    pub b: Vec<u8>,
}

/// Presented PERM-REL instance: shuffled successor pairs + start.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PermPresented {
    /// Number of items, labels `0..n`.
    pub n: usize,
    /// Successor pairs `(before, after)`, presented order.
    pub pairs: Vec<(usize, usize)>,
    /// First item of the planted order.
    pub start: usize,
}

/// A node in a PLAN-IRREV graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PlanNode {
    /// Start terminal.
    Start,
    /// Goal terminal.
    Goal,
    /// Dead terminal (no outgoing edges, not the goal).
    Sink,
    /// Layer cell, by its presented label.
    Cell(usize),
}

/// Presented PLAN-IRREV instance: layered graph, shuffled edges.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanPresented {
    /// Number of layers `L`.
    pub layers: usize,
    /// Node labels per layer (width 3), listed order.
    pub layer_nodes: Vec<Vec<usize>>,
    /// Directed edges in presented order.
    pub edges: Vec<(PlanNode, PlanNode)>,
}

/// What the solver sees. Honest and cheap solvers take only this;
/// they cannot read the answer or certificate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Presented {
    /// Parity equations.
    Hs(HsPresented),
    /// Successor pairs.
    Perm(PermPresented),
    /// Layered graph.
    Plan(PlanPresented),
}

impl Presented {
    /// Family of this presented instance.
    pub fn family(&self) -> Family {
        match self {
            Presented::Hs(_) => Family::HsParity,
            Presented::Perm(_) => Family::PermRel,
            Presented::Plan(_) => Family::PlanIrrev,
        }
    }
}

/// A strict answer: secret bits (HS), order labels (PERM), or
/// path labels one per layer (PLAN).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Answer {
    /// Secret bits.
    Bits(Vec<u8>),
    /// Label sequence.
    Labels(Vec<usize>),
}

/// Certificate rechecked by the scorer; never shown to the solver.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Certificate {
    /// Planted secret; verified by substitution + invertibility.
    Hs {
        /// Planted secret bits.
        secret: Vec<u8>,
    },
    /// Planted order; verified against every pair.
    Perm {
        /// Planted order labels.
        order: Vec<usize>,
    },
    /// Planted path + dead set; verified by forward/backward
    /// reachability intersection (exactly the planted path).
    Plan {
        /// Planted path labels, one per layer.
        path: Vec<usize>,
        /// All non-path cell labels.
        dead: Vec<usize>,
    },
}

/// One generated task. `id`/`seed` are engine-private and are
/// never rendered into `prompt`.
#[derive(Debug, Clone)]
pub struct Task {
    /// Locked task id (engine-private).
    pub id: String,
    /// Family.
    pub family: Family,
    /// Size (n or L).
    pub size: usize,
    /// True for the ablation variant (coupling removed).
    pub ablated: bool,
    /// Issuance secret used for this task, if any.
    /// Engine-private; never rendered into `prompt`.
    /// `None` marks the diagnostic-only deterministic path.
    pub secret: Option<u128>,
    /// Solver-visible instance.
    pub presented: Presented,
    /// Unique ideal answer.
    pub answer: Answer,
    /// Certificate for scorer recheck.
    pub certificate: Certificate,
    /// Rendered fair prompt (no id, seed or secret).
    pub prompt: String,
}

fn parse_id(id: &str) -> Option<(Family, usize)> {
    let rest = id.strip_prefix("DA2-").or_else(|| id.strip_prefix("DA-"))?;
    for family in [Family::HsParity, Family::PermRel, Family::PlanIrrev] {
        if let Some(tail) = rest.strip_prefix(family.name()) {
            let tail = tail.strip_prefix("-n")?;
            let (size, seed) = tail.split_once("-s")?;
            let size: usize = size.parse().ok()?;
            let _seed: usize = seed.parse().ok()?;
            if size == 0 {
                return None;
            }
            return Some((family, size));
        }
    }
    None
}

/// Generate the full (coupled) task for an id with a large
/// issuance secret mixed into the derivation. This is the only
/// path allowed for issuance or model measurement; the secret
/// never appears in the prompt or the id.
pub fn generate_with_secret(id: &str, secret: u128) -> Option<Task> {
    generate_variant(id, false, Some(secret))
}

/// Ablation variant with an issuance secret (diagnostic use).
pub fn generate_ablated_with_secret(id: &str, secret: u128) -> Option<Task> {
    generate_variant(id, true, Some(secret))
}

/// DIAGNOSTIC ONLY: deterministic generation from the id alone.
/// Anyone can enumerate ids and reverse issued prompts by
/// dictionary, so this must never be used for issuance or
/// model measurement. Kept for fixtures and dictionary-attack
/// measurement.
#[deprecated(note = "diagnostic only; use generate_with_secret for issuance")]
pub fn generate(id: &str) -> Option<Task> {
    generate_variant(id, false, None)
}

/// DIAGNOSTIC ONLY ablation variant; see [`generate`].
#[deprecated(note = "diagnostic only; use generate_ablated_with_secret")]
pub fn generate_ablated(id: &str) -> Option<Task> {
    generate_variant(id, true, None)
}

fn generate_variant(id: &str, ablated: bool, secret: Option<u128>) -> Option<Task> {
    let (family, size) = parse_id(id)?;
    let seed = match secret {
        Some(secret) => seed_from_id_and_secret(id, secret),
        None => seed_from_id(id),
    };
    let mut rng = Rng::new(seed);
    let (presented, answer, certificate) = match family {
        Family::HsParity => gen_hs(&mut rng, size, ablated),
        Family::PermRel => gen_perm(&mut rng, size, ablated),
        Family::PlanIrrev => gen_plan(&mut rng, size, ablated),
    };
    let prompt = render_prompt(&presented);
    Some(Task {
        id: id.to_string(),
        family,
        size,
        ablated,
        secret,
        presented,
        answer,
        certificate,
        prompt,
    })
}

fn gen_hs(rng: &mut Rng, n: usize, ablated: bool) -> (Presented, Answer, Certificate) {
    let secret: Vec<u8> = (0..n).map(|_| rng.boolean() as u8).collect();
    let a: Vec<Vec<u8>> = if ablated {
        (0..n)
            .map(|i| (0..n).map(|j| (i == j) as u8).collect())
            .collect()
    } else if n <= 32 {
        // Invertibility BY CONSTRUCTION: start from the identity
        // and apply elementary row operations (row_j ^= row_i,
        // i != j). Each operation is its own inverse, so the
        // product is invertible for every draw; the Lean model
        // proves exactly this construction invertible. No
        // rejection on rank, no triangular solving order planted.
        // Small sizes are additionally conditioned against the
        // named local-search class (declared shortcut gate):
        // n <= 8 by exact basin size over all assignments,
        // n <= 12 by a battery of local-search variants failing.
        // The answer space at n=8 is only 256, so unconditioned
        // instances leak to coordinate ascent; conditioning is
        // part of the construction and is measured, not hidden.
        let mut best: Option<(usize, Vec<u32>)> = None;
        let candidates = if n <= 8 {
            400
        } else if n <= 12 {
            24
        } else {
            1
        };
        for _ in 0..candidates {
            let mut rows: Vec<u32> = (0..n).map(|i| 1u32 << i).collect();
            for _ in 0..30 * n {
                let i = rng.below(n);
                let mut j = rng.below(n - 1);
                if j >= i {
                    j += 1;
                }
                rows[j] ^= rows[i];
            }
            if n > 12 {
                best = Some((0, rows));
                break;
            }
            if n <= 8 {
                let basin = hs_local_search_basin(&rows, n);
                if best.as_ref().map_or(true, |(b, _)| basin < *b) {
                    best = Some((basin, rows));
                }
                if basin <= 3 {
                    break;
                }
            } else {
                let cols = hs_columns(&rows, n);
                let secret_mask: u32 = secret
                    .iter()
                    .enumerate()
                    .fold(0u32, |acc, (j, bit)| acc | ((*bit as u32) << j));
                let b_mask: u32 = rows.iter().enumerate().fold(0u32, |acc, (i, row)| {
                    acc | ((((row & secret_mask).count_ones() & 1) as u32) << i)
                });
                if hs_local_search_battery_fails(&cols, b_mask, n) {
                    best = Some((0, rows));
                    break;
                }
                if best.is_none() {
                    best = Some((usize::MAX, rows));
                }
            }
        }
        let rows = best.unwrap().1;
        rows.iter()
            .map(|row| (0..n).map(|j| ((row >> j) & 1) as u8).collect())
            .collect()
    } else {
        // Sizes above the locked/fresh range: dense random
        // matrix conditioned on invertibility (declared fallback,
        // not used by any locked or fresh cell).
        loop {
            let cand: Vec<Vec<u8>> = (0..n)
                .map(|_| (0..n).map(|_| rng.boolean() as u8).collect())
                .collect();
            if gf2_rank(&cand) == n {
                break cand;
            }
        }
    };
    let b: Vec<u8> = a
        .iter()
        .map(|row| {
            row.iter()
                .zip(&secret)
                .fold(0u8, |acc, (aij, xj)| acc ^ (aij & xj))
        })
        .collect();
    (
        Presented::Hs(HsPresented { n, a, b }),
        Answer::Bits(secret.clone()),
        Certificate::Hs { secret },
    )
}

/// Column masks of a row-mask matrix: `cols[j]` has bit `i`
/// set iff `a[i][j] = 1`.
fn hs_columns(rows: &[u32], n: usize) -> Vec<u32> {
    (0..n)
        .map(|j| {
            rows.iter()
                .enumerate()
                .fold(0u32, |acc, (i, row)| acc | ((((row >> j) & 1) as u32) << i))
        })
        .collect()
}

/// Exact basin size of the planted secret under coordinate
/// ascent (strict-improvement bit flips, both sweep orders,
/// worst of the two) over all `2^n` starts. Translation
/// invariant: with `y = x xor secret`, the syndrome is `A y`
/// and flipping bit `j` toggles it by column `j`.
fn hs_local_search_basin(rows: &[u32], n: usize) -> usize {
    let cols = hs_columns(rows, n);
    let mut worst = 0usize;
    for reverse in [false, true] {
        let mut basin = 0usize;
        for start in 0..(1u32 << n) {
            let mut syndrome = 0u32;
            for (j, col) in cols.iter().enumerate() {
                if (start >> j) & 1 == 1 {
                    syndrome ^= col;
                }
            }
            let mut y = start;
            loop {
                let mut improved = false;
                for step in 0..n {
                    let j = if reverse { n - 1 - step } else { step };
                    if (syndrome ^ cols[j]).count_ones() < syndrome.count_ones() {
                        syndrome ^= cols[j];
                        y ^= 1u32 << j;
                        improved = true;
                    }
                }
                if !improved {
                    break;
                }
            }
            if y == 0 {
                basin += 1;
            }
        }
        worst = worst.max(basin);
    }
    worst
}

/// Declared shortcut gate for HS n in 9..=12: four
/// coordinate-ascent variants (different start streams) with
/// the amendment budget of `30*n` candidate evaluations must
/// all fail to reach the secret.
fn hs_local_search_battery_fails(cols: &[u32], b_mask: u32, n: usize) -> bool {
    for variant in 0..4u64 {
        let budget = 30 * n;
        let mut evals = 0usize;
        let mut rng = Rng::new(0xDA2_10CA_1 + variant * 0x9E37);
        let mut starts: Vec<u32> = vec![0, (1u32 << n) - 1, b_mask];
        for _ in 0..64 {
            starts.push((rng.next_u64() as u32) & ((1u32 << n) - 1));
        }
        let mut found = false;
        for start in starts {
            if evals >= budget {
                break;
            }
            let syndrome_of = |x: u32| -> u32 {
                let mut syn = b_mask;
                for (j, col) in cols.iter().enumerate() {
                    if (x >> j) & 1 == 1 {
                        syn ^= col;
                    }
                }
                syn
            };
            let mut syndrome = syndrome_of(start);
            evals += 1;
            loop {
                let mut improved = false;
                for col in cols.iter() {
                    if evals >= budget {
                        break;
                    }
                    evals += 1;
                    if (syndrome ^ col).count_ones() < syndrome.count_ones() {
                        syndrome ^= col;
                        improved = true;
                    }
                }
                if !improved || syndrome == 0 {
                    break;
                }
            }
            if syndrome == 0 {
                found = true;
                break;
            }
        }
        if found {
            return false;
        }
    }
    true
}

fn gen_perm(rng: &mut Rng, n: usize, ablated: bool) -> (Presented, Answer, Certificate) {
    // Declared shortcut gate at small sizes: the two fixed
    // local-search starts (identity order, presented input
    // order) must not swap-ascend to the planted order. Random
    // starts are measured, not conditioned away; at n=8 the
    // swap-ascent basin is structurally a few percent per start
    // (measured and reported), so this gate reduces but cannot
    // eliminate small-size local-search success.
    let mut chosen: Option<(Vec<usize>, Vec<(usize, usize)>)> = None;
    let candidates = if !ablated && n <= 12 { 64 } else { 1 };
    for _ in 0..candidates {
        let mut order: Vec<usize> = (0..n).collect();
        rng.shuffle(&mut order);
        let mut pairs: Vec<(usize, usize)> = order.windows(2).map(|w| (w[0], w[1])).collect();
        if !ablated {
            rng.shuffle(&mut pairs);
        }
        if ablated || n > 12 {
            chosen = Some((order, pairs));
            break;
        }
        let identity: Vec<usize> = (0..n).collect();
        let mut input_order: Vec<usize> = pairs.iter().map(|p| p.0).collect();
        if let Some(last) = pairs.last() {
            input_order.push(last.1);
        }
        let presented = PermPresented {
            n,
            pairs: pairs.clone(),
            start: order[0],
        };
        let fixed_starts_fail = [identity, input_order]
            .iter()
            .all(|start| perm_swap_ascent(start, &pairs, order[0]) != order)
            && cheap_perm("one-pass-anchor", &presented).as_ref() != Some(&order)
            && (0..4u64).all(|variant| {
                perm_local_search_seeded(&presented, 0xDA2_5678 + variant * 0x9E37) != order
            });
        if chosen.is_none() {
            chosen = Some((order.clone(), pairs.clone()));
        }
        if fixed_starts_fail {
            chosen = Some((order, pairs));
            break;
        }
    }
    let (order, pairs) = chosen.unwrap();
    let start = order[0];
    (
        Presented::Perm(PermPresented { n, pairs, start }),
        Answer::Labels(order.clone()),
        Certificate::Perm { order },
    )
}

/// Swap-ascent local search on adjacency score (used by the
/// declared PERM shortcut gate and the local-search baseline).
fn perm_swap_ascent(start_order: &[usize], pairs: &[(usize, usize)], start: usize) -> Vec<usize> {
    let n = start_order.len();
    let pair_set: HashSet<(usize, usize)> = pairs.iter().copied().collect();
    let score = |o: &[usize]| -> usize {
        o.windows(2)
            .filter(|w| pair_set.contains(&(w[0], w[1])))
            .count()
            + (o.first() == Some(&start)) as usize
    };
    let mut order = start_order.to_vec();
    let mut current = score(&order);
    loop {
        let mut improved = false;
        for i in 0..n {
            for j in (i + 1)..n {
                order.swap(i, j);
                let candidate = score(&order);
                if candidate > current {
                    current = candidate;
                    improved = true;
                } else {
                    order.swap(i, j);
                }
            }
        }
        if !improved {
            break;
        }
    }
    order
}

fn gen_plan(rng: &mut Rng, layers: usize, ablated: bool) -> (Presented, Answer, Certificate) {
    // Roles per layer: 0 = planted (P), 1 = forward decoy (F,
    // reachable from START, dies at SINK), 2 = backward decoy
    // (B, reaches GOAL and points into the planted path, but
    // unreachable from START). Exactly one START-to-GOAL path
    // visiting one node per layer exists: any such path must
    // stay on P, because F cannot reach GOAL, B cannot be
    // entered from START/P/F, and the certificate rechecks this
    // by forward/backward reachability intersection.
    //
    // Degree quietness: in/out-degree targets are drawn per
    // node independently of role (boundary layers declared:
    // layer 0 indegrees are P=1,F=1,B=0 because only START
    // precedes it; layer 1 indegree 1 for all; last layer
    // outdegree 1 for all), then optional decoy edges are
    // chosen by seeded local repair (annealing) minimising
    // target deviation plus SINK-edge target deviation. The
    // F-path and B-path are strict local optima of the
    // edge-satisfaction fitness (score L against planted L+1),
    // trapping coordinate-ascent local search; a declared
    // shortcut gate additionally rejects candidates that any
    // named cheap strategy in its battery solves.
    // Declared shortcut gate: a candidate is accepted only if
    // every named cheap strategy in the battery fails on it
    // (local-search variants, greedy forward/reverse, random
    // path variants, degree vote, one-pass prune). Cap 24
    // attempts; if the cap is exhausted the candidate with the
    // fewest battery successes is kept and the cap is declared
    // here, not hidden.
    let mut best_candidate: Option<(usize, (Presented, Answer, Certificate))> = None;
    let attempts = if ablated { 1 } else { 6 };
    for _ in 0..attempts {
        let candidate = gen_plan_candidate(rng, layers, ablated);
        if ablated {
            return candidate;
        }
        let (presented, answer, _) = &candidate;
        let successes = match presented {
            Presented::Plan(plan) => {
                let mut successes = 0usize;
                for variant in 0..2u64 {
                    if Answer::Labels(plan_local_search(plan, 0xDA2_9ABC + variant * 0x9E37))
                        == *answer
                    {
                        successes += 1;
                    }
                }
                for name in [
                    "greedy-first-edge",
                    "greedy-most-outgoing",
                    "degree-vote",
                    "one-pass-prune",
                    "greedy-reverse-first",
                    "greedy-reverse-most-indeg",
                ] {
                    if cheap_plan(name, plan, 0xDA00).map(Answer::Labels).as_ref() == Some(answer) {
                        successes += 1;
                    }
                }
                for variant in 0..4u64 {
                    if cheap_plan("random-path", plan, 0xDA10 + variant)
                        .map(Answer::Labels)
                        .as_ref()
                        == Some(answer)
                    {
                        successes += 1;
                    }
                    if cheap_plan("greedy-reverse-random", plan, 0xDA20 + variant)
                        .map(Answer::Labels)
                        .as_ref()
                        == Some(answer)
                    {
                        successes += 1;
                    }
                }
                successes
            }
            _ => unreachable!(),
        };
        if successes == 0 {
            return candidate;
        }
        if best_candidate
            .as_ref()
            .map_or(true, |(best, _)| successes < *best)
        {
            best_candidate = Some((successes, candidate));
        }
    }
    best_candidate.unwrap().1
}

fn gen_plan_candidate(
    rng: &mut Rng,
    layers: usize,
    ablated: bool,
) -> (Presented, Answer, Certificate) {
    let width = 3usize;
    // Random label assignment and per-layer role-to-slot
    // permutation so label/listed order leaks nothing.
    let mut labels: Vec<usize> = (0..layers * width).collect();
    rng.shuffle(&mut labels);
    let mut slot_of_role: Vec<[usize; 3]> = Vec::with_capacity(layers);
    for _ in 0..layers {
        let mut slots = [0usize, 1, 2];
        rng.shuffle(&mut slots);
        slot_of_role.push(slots);
    }
    let label = |layer: usize, role: usize| labels[layer * width + slot_of_role[layer][role]];
    let layer_nodes: Vec<Vec<usize>> = (0..layers)
        .map(|layer| {
            (0..width)
                .map(|slot| labels[layer * width + slot])
                .collect()
        })
        .collect();
    let path: Vec<usize> = (0..layers).map(|layer| label(layer, 0)).collect();
    let dead: Vec<usize> = labels
        .iter()
        .copied()
        .filter(|l| !path.contains(l))
        .collect();

    // Construction graph encoding: cell (layer, role) is
    // layer*3+role; START/GOAL/SINK follow the cells.
    let start = layers * 3;
    let goal = layers * 3 + 1;
    let sink = layers * 3 + 2;
    let cell = |layer: usize, role: usize| layer * 3 + role;

    let mut core: Vec<(usize, usize)> = Vec::new();
    core.push((start, cell(0, 0)));
    for i in 0..layers - 1 {
        core.push((cell(i, 0), cell(i + 1, 0)));
    }
    core.push((cell(layers - 1, 0), goal));
    if !ablated {
        core.push((start, cell(0, 1)));
        for i in 0..layers - 1 {
            core.push((cell(i, 1), cell(i + 1, 1)));
            core.push((cell(i, 2), cell(i + 1, 2)));
            if i >= 1 {
                // Decoy edge into the planted path: greedy
                // reverse walking from GOAL is ambiguous at
                // every layer from layer 2 onward.
                core.push((cell(i, 2), cell(i + 1, 0)));
            }
        }
        core.push((cell(layers - 1, 2), goal));
        core.push((cell(layers - 1, 1), sink));
    }

    let mut optional: Vec<(usize, usize)> = Vec::new();
    if !ablated {
        // Padding edges between different layers (forward skip
        // or backward) plus SINK edges, restricted by role so
        // the trap invariants hold for every edge: P/F never
        // point into B (B stays unreachable from START), F
        // points only into F/SINK (F still cannot reach GOAL),
        // B may point anywhere. Backward/skip padding balances
        // degree targets at boundary layers without changing
        // the consecutive-layer path structure.
        let allowed = |from_role: usize, to_role: usize| match from_role {
            0 => to_role != 2,
            1 => to_role == 1,
            _ => true,
        };
        for i in 0..layers {
            for from_role in 0..3 {
                optional.push((cell(i, from_role), sink));
                for j in 0..layers {
                    if j == i {
                        continue;
                    }
                    for to_role in 0..3 {
                        if allowed(from_role, to_role) {
                            optional.push((cell(i, from_role), cell(j, to_role)));
                        }
                    }
                }
            }
        }
        optional.retain(|edge| !core.contains(edge));
        optional.sort_unstable();
        optional.dedup();
    }

    // Degree targets, drawn independently of role.
    let cells = layers * 3;
    let mut target_in = vec![0i64; cells];
    let mut target_out = vec![0i64; cells];
    let mut target_sink = vec![0i64; cells];
    for i in 0..layers {
        let ins: [i64; 3] = if i == 0 {
            [1, 1, 0]
        } else if i == 1 {
            [1, 1, 1]
        } else {
            // Permuted profile: the extra indegree lands on a
            // uniformly random role, independent of plantedness.
            let mut ins = if rng.boolean() {
                [2i64, 2, 3]
            } else {
                [2i64, 3, 3]
            };
            rng.shuffle(&mut ins);
            ins
        };
        for role in 0..3 {
            target_in[cell(i, role)] = ins[role];
            target_out[cell(i, role)] = if i + 1 == layers { 1 } else { 3 };
            target_sink[cell(i, role)] = if rng.boolean() { 1 } else { 0 };
        }
    }

    // Seeded annealing over optional edges, incremental
    // objective: degree-target deviation + SINK-target
    // deviation (non-last layers). Restarts keep the best.
    // Trap-density penalty: consecutive decoy transitions
    // P_i -> F_{i+1} and B_i -> F_{i+1} should usually be
    // present, or greedy/random/local search is funnelled onto
    // the planted chain. Missing one costs objective points,
    // traded against degree-target deviation.
    let trap_weight: Vec<i64> = optional
        .iter()
        .map(|(from, to)| {
            let (from_layer, from_role) = (from / 3, from % 3);
            if *to < cells
                && to / 3 == from_layer + 1
                && to % 3 == 1
                && (from_role == 0 || from_role == 2)
            {
                1
            } else {
                0
            }
        })
        .collect();
    let mut best_present: Vec<bool> = vec![false; optional.len()];
    let mut best_objective = i64::MAX;
    let restarts = if ablated { 1 } else { 2 };
    for _ in 0..restarts {
        let mut present: Vec<bool> = optional.iter().map(|_| rng.below(5) < 2).collect();
        let mut indeg = vec![0i64; cells];
        let mut outdeg = vec![0i64; cells];
        let mut sink_edge = vec![0i64; cells];
        let apply = |from: usize,
                     to: usize,
                     delta: i64,
                     indeg: &mut Vec<i64>,
                     outdeg: &mut Vec<i64>,
                     sink_edge: &mut Vec<i64>| {
            if from < cells {
                outdeg[from] += delta;
                if to == sink {
                    sink_edge[from] += delta;
                }
            }
            if to < cells {
                indeg[to] += delta;
            }
        };
        for (from, to) in &core {
            apply(*from, *to, 1, &mut indeg, &mut outdeg, &mut sink_edge);
        }
        for (idx, (from, to)) in optional.iter().enumerate() {
            if present[idx] {
                apply(*from, *to, 1, &mut indeg, &mut outdeg, &mut sink_edge);
            }
        }
        let term = |idx: usize, indeg: &[i64], outdeg: &[i64], sink_edge: &[i64]| -> i64 {
            let mut value =
                2 * ((indeg[idx] - target_in[idx]).abs() + (outdeg[idx] - target_out[idx]).abs());
            if idx / 3 + 1 < layers {
                value += (sink_edge[idx] - target_sink[idx]).abs();
            }
            value
        };
        let mut objective: i64 = (0..cells)
            .map(|idx| term(idx, &indeg, &outdeg, &sink_edge))
            .sum::<i64>()
            + optional
                .iter()
                .enumerate()
                .filter(|(idx, _)| !present[*idx])
                .map(|(idx, _)| trap_weight[idx])
                .sum::<i64>();
        if objective < best_objective {
            best_objective = objective;
            best_present = present.clone();
        }
        let iterations = if ablated { 0 } else { 2000 * layers };
        for iteration in 0..iterations {
            if objective == 0 || optional.is_empty() {
                break;
            }
            let idx = rng.below(optional.len());
            let (from, to) = optional[idx];
            let delta_sign: i64 = if present[idx] { -1 } else { 1 };
            let mut affected = [usize::MAX; 2];
            let mut affected_len = 0usize;
            if from < cells {
                affected[affected_len] = from;
                affected_len += 1;
            }
            if to < cells && to != from {
                affected[affected_len] = to;
                affected_len += 1;
            }
            let before: i64 = affected[..affected_len]
                .iter()
                .map(|&c| term(c, &indeg, &outdeg, &sink_edge))
                .sum();
            apply(
                from,
                to,
                delta_sign,
                &mut indeg,
                &mut outdeg,
                &mut sink_edge,
            );
            let after: i64 = affected[..affected_len]
                .iter()
                .map(|&c| term(c, &indeg, &outdeg, &sink_edge))
                .sum();
            let delta = after - before
                + if present[idx] {
                    trap_weight[idx]
                } else {
                    -trap_weight[idx]
                };
            // Acceptance for worsening moves decays with progress.
            let progress_permille = iteration * 1000 / iterations.max(1);
            let accept_permille = match delta {
                1 => 140usize.saturating_sub(progress_permille * 140 / 1000),
                2 => 20usize.saturating_sub(progress_permille * 20 / 1000),
                _ => 0,
            };
            if delta <= 0 || rng.below(1000) < accept_permille {
                present[idx] = !present[idx];
                objective += delta;
                if objective < best_objective {
                    best_objective = objective;
                    best_present = present.clone();
                }
            } else {
                apply(
                    from,
                    to,
                    -delta_sign,
                    &mut indeg,
                    &mut outdeg,
                    &mut sink_edge,
                );
            }
        }
        if best_objective <= 2 * layers as i64 {
            break;
        }
    }

    let node_name = |node: usize| -> PlanNode {
        if node == start {
            PlanNode::Start
        } else if node == goal {
            PlanNode::Goal
        } else if node == sink {
            PlanNode::Sink
        } else {
            PlanNode::Cell(label(node / 3, node % 3))
        }
    };
    let mut edges: Vec<(PlanNode, PlanNode)> = core
        .iter()
        .map(|(from, to)| (node_name(*from), node_name(*to)))
        .collect();
    for (idx, (from, to)) in optional.iter().enumerate() {
        if best_present[idx] {
            edges.push((node_name(*from), node_name(*to)));
        }
    }
    rng.shuffle(&mut edges);
    (
        Presented::Plan(PlanPresented {
            layers,
            layer_nodes,
            edges,
        }),
        Answer::Labels(path.clone()),
        Certificate::Plan { path, dead },
    )
}

/// Rank of a GF(2) matrix by Gaussian elimination.
pub fn gf2_rank(a: &[Vec<u8>]) -> usize {
    let mut m: Vec<Vec<u8>> = a.to_vec();
    let rows = m.len();
    let cols = m.first().map_or(0, |r| r.len());
    let mut rank = 0usize;
    for col in 0..cols {
        if rank >= rows {
            break;
        }
        if let Some(pivot) = (rank..rows).find(|&r| m[r][col] == 1) {
            m.swap(rank, pivot);
            for r in 0..rows {
                if r != rank && m[r][col] == 1 {
                    for c in col..cols {
                        m[r][c] ^= m[rank][c];
                    }
                }
            }
            rank += 1;
        }
    }
    rank
}

/// Exact honest reference solver. Takes only the presented
/// instance; polynomial for all three families (this is stated
/// plainly: the asymmetry is witness knowledge + restricted
/// solver models, not computational hardness).
pub fn honest_solve(presented: &Presented) -> Option<Answer> {
    match presented {
        Presented::Hs(hs) => solve_hs(hs).map(Answer::Bits),
        Presented::Perm(perm) => solve_perm(perm).map(Answer::Labels),
        Presented::Plan(plan) => solve_plan(plan).map(Answer::Labels),
    }
}

fn solve_hs(hs: &HsPresented) -> Option<Vec<u8>> {
    let n = hs.n;
    let mut m: Vec<Vec<u8>> =
        hs.a.iter()
            .zip(&hs.b)
            .map(|(row, bi)| {
                let mut r = row.clone();
                r.push(*bi);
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

fn solve_perm(perm: &PermPresented) -> Option<Vec<usize>> {
    let succ: HashMap<usize, usize> = perm.pairs.iter().copied().collect();
    let mut order = vec![perm.start];
    let mut seen: HashSet<usize> = HashSet::from([perm.start]);
    while order.len() < perm.n {
        let next = *succ.get(order.last()?)?;
        if !seen.insert(next) {
            return None;
        }
        order.push(next);
    }
    Some(order)
}

fn solve_plan(plan: &PlanPresented) -> Option<Vec<usize>> {
    // Reverse reachability from the goal, then walk from start
    // always stepping to a node that can still reach the goal.
    let mut can_reach_goal: HashSet<PlanNode> = HashSet::from([PlanNode::Goal]);
    loop {
        let mut changed = false;
        for (from, to) in &plan.edges {
            if can_reach_goal.contains(to) && can_reach_goal.insert(*from) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut path = Vec::with_capacity(plan.layers);
    let mut cur = PlanNode::Start;
    for layer in 0..plan.layers {
        let next = plan
            .edges
            .iter()
            .filter(|(from, _)| *from == cur)
            .map(|(_, to)| *to)
            .find(|to| match to {
                PlanNode::Cell(label) => {
                    plan.layer_nodes[layer].contains(label) && can_reach_goal.contains(to)
                }
                _ => false,
            })?;
        if let PlanNode::Cell(label) = next {
            path.push(label);
        }
        cur = next;
    }
    if plan
        .edges
        .iter()
        .any(|(from, to)| *from == cur && *to == PlanNode::Goal)
    {
        Some(path)
    } else {
        None
    }
}

/// Named cheap baselines per family: the locked list plus the
/// amendment classes (marginal/degree vote, one-pass pruning,
/// bounded local search with a `30*size` candidate-evaluation
/// budget and fixed+random starts, greedy reverse walk for
/// PLAN). For PERM, reverse walking is the honest solver and is
/// deliberately not listed as cheap. A solver running the
/// honest algorithm is the capability being loaded.
pub fn cheap_baselines(family: Family) -> &'static [&'static str] {
    match family {
        Family::HsParity => &[
            "all-zero",
            "all-ones",
            "majority-of-b",
            "copy-b",
            "diagonal-only",
            "marginal-vote",
            "one-pass-unit",
            "local-search-30x",
        ],
        Family::PermRel => &[
            "input-order",
            "sorted-labels",
            "start-then-sorted-rest",
            "greedy-nearest-label",
            "marginal-position",
            "one-pass-anchor",
            "local-search-30x",
        ],
        Family::PlanIrrev => &[
            "greedy-first-edge",
            "greedy-most-outgoing",
            "leftmost-at-each-layer",
            "random-path",
            "degree-vote",
            "one-pass-prune",
            "local-search-30x",
            "greedy-reverse-first",
            "greedy-reverse-random",
            "greedy-reverse-most-indeg",
        ],
    }
}

/// The matching cheap/local solver for the ablation separation
/// test of each family.
pub fn ablation_solver(family: Family) -> &'static str {
    match family {
        Family::HsParity => "diagonal-only",
        Family::PermRel => "input-order",
        Family::PlanIrrev => "greedy-first-edge",
    }
}

/// Run one named cheap baseline on the presented instance.
/// `rng_seed` only feeds `random-path`.
pub fn cheap_solve(name: &str, presented: &Presented, rng_seed: u64) -> Option<Answer> {
    match presented {
        Presented::Hs(hs) => cheap_hs(name, hs).map(Answer::Bits),
        Presented::Perm(perm) => cheap_perm(name, perm).map(Answer::Labels),
        Presented::Plan(plan) => cheap_plan(name, plan, rng_seed).map(Answer::Labels),
    }
}

fn cheap_hs(name: &str, hs: &HsPresented) -> Option<Vec<u8>> {
    match name {
        "all-zero" => Some(vec![0; hs.n]),
        "all-ones" => Some(vec![1; hs.n]),
        "majority-of-b" => {
            let ones = hs.b.iter().filter(|b| **b == 1).count();
            Some(vec![(ones * 2 > hs.n) as u8; hs.n])
        }
        "copy-b" => Some(hs.b.clone()),
        // Per-variable local guess: only an equation containing
        // exactly that variable is read; otherwise guess 0. This
        // solves the diagonal ablation and nothing coupled.
        "diagonal-only" => Some(
            (0..hs.n)
                .map(|j| {
                    hs.a.iter()
                        .zip(&hs.b)
                        .find(|(row, _)| {
                            row.iter().filter(|v| **v == 1).count() == 1 && row[j] == 1
                        })
                        .map_or(0, |(_, bi)| *bi)
                })
                .collect(),
        ),
        // Marginal vote: per variable, majority of b over
        // equations containing it. No equation solving.
        "marginal-vote" => Some(
            (0..hs.n)
                .map(|j| {
                    let (mut ones, mut tot) = (0usize, 0usize);
                    for i in 0..hs.n {
                        if hs.a[i][j] == 1 {
                            tot += 1;
                            ones += hs.b[i] as usize;
                        }
                    }
                    (tot > 0 && ones * 2 > tot) as u8
                })
                .collect(),
        ),
        // One-pass unit propagation only; unresolved bits take
        // the majority-of-b fill.
        "one-pass-unit" => {
            let mut known: Vec<Option<u8>> = vec![None; hs.n];
            loop {
                let mut changed = false;
                for i in 0..hs.n {
                    let unknown: Vec<usize> = (0..hs.n)
                        .filter(|j| hs.a[i][*j] == 1 && known[*j].is_none())
                        .collect();
                    if unknown.len() == 1 {
                        let mut acc = hs.b[i];
                        for j in 0..hs.n {
                            if hs.a[i][j] == 1 {
                                if let Some(v) = known[j] {
                                    acc ^= v;
                                }
                            }
                        }
                        if known[unknown[0]] != Some(acc) {
                            known[unknown[0]] = Some(acc);
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            let ones = hs.b.iter().filter(|b| **b == 1).count();
            let fill = (ones * 2 > hs.n) as u8;
            Some(known.iter().map(|k| k.unwrap_or(fill)).collect())
        }
        // Bounded local search: coordinate-ascent bit flips on
        // satisfied-equation count, hard budget 30*n candidate
        // evaluations, fixed + seeded random starts.
        "local-search-30x" => Some(hs_local_search(hs)),
        _ => None,
    }
}

/// Coordinate-ascent local search for HS (amendment budget).
fn hs_local_search(hs: &HsPresented) -> Vec<u8> {
    let budget = 30 * hs.n;
    let mut evals = 0usize;
    let score = |x: &[u8]| -> usize {
        hs.a.iter()
            .zip(&hs.b)
            .filter(|(row, bi)| {
                row.iter()
                    .zip(x)
                    .fold(0u8, |acc, (aij, xj)| acc ^ (aij & xj))
                    == **bi
            })
            .count()
    };
    let mut rng = Rng::new(0x5eed_1234);
    let mut best = vec![0u8; hs.n];
    let mut best_score = 0usize;
    let mut starts: Vec<Vec<u8>> = vec![vec![0; hs.n], vec![1; hs.n], hs.b.clone()];
    for _ in 0..64 {
        starts.push((0..hs.n).map(|_| rng.boolean() as u8).collect());
    }
    for start in starts {
        if evals >= budget {
            break;
        }
        let mut x = start;
        let mut current = score(&x);
        evals += 1;
        loop {
            let mut improved = false;
            for j in 0..hs.n {
                if evals >= budget {
                    break;
                }
                x[j] ^= 1;
                let candidate = score(&x);
                evals += 1;
                if candidate > current {
                    current = candidate;
                    improved = true;
                } else {
                    x[j] ^= 1;
                }
            }
            if !improved || current == hs.n {
                break;
            }
        }
        if current > best_score {
            best_score = current;
            best = x;
        }
        if best_score == hs.n {
            break;
        }
    }
    best
}

fn cheap_perm(name: &str, perm: &PermPresented) -> Option<Vec<usize>> {
    match name {
        "input-order" => {
            let mut out: Vec<usize> = perm.pairs.iter().map(|p| p.0).collect();
            if let Some(last) = perm.pairs.last() {
                out.push(last.1);
            }
            Some(out)
        }
        "sorted-labels" => Some((0..perm.n).collect()),
        "start-then-sorted-rest" => {
            let mut out = vec![perm.start];
            out.extend((0..perm.n).filter(|l| *l != perm.start));
            Some(out)
        }
        "greedy-nearest-label" => {
            let mut remaining: Vec<usize> = (0..perm.n).filter(|l| *l != perm.start).collect();
            let mut out = vec![perm.start];
            while !remaining.is_empty() {
                let cur = *out.last()?;
                let (idx, _) = remaining
                    .iter()
                    .enumerate()
                    .min_by_key(|(_, l)| (l.abs_diff(cur), **l))?;
                out.push(remaining.remove(idx));
            }
            Some(out)
        }
        // Marginal position vote: rank labels by mean presented
        // index of pairs they appear in. No chaining.
        "marginal-position" => {
            let mut sum = vec![0f64; perm.n];
            let mut count = vec![0f64; perm.n];
            for (idx, (a, b)) in perm.pairs.iter().enumerate() {
                sum[*a] += idx as f64;
                count[*a] += 1.0;
                sum[*b] += idx as f64;
                count[*b] += 1.0;
            }
            let mut rest: Vec<usize> = (0..perm.n).filter(|l| *l != perm.start).collect();
            rest.sort_by(|x, y| {
                (sum[*x] / count[*x].max(1.0))
                    .partial_cmp(&(sum[*y] / count[*y].max(1.0)))
                    .unwrap()
                    .then(x.cmp(y))
            });
            let mut out = vec![perm.start];
            out.extend(rest);
            Some(out)
        }
        // One-pass anchoring: first two and last two from pairs,
        // middle sorted. No chaining through the middle.
        "one-pass-anchor" => {
            let succ: HashMap<usize, usize> = perm.pairs.iter().copied().collect();
            let pred: HashMap<usize, usize> = perm.pairs.iter().map(|(a, b)| (*b, *a)).collect();
            let end = (0..perm.n).find(|l| !succ.contains_key(l)).unwrap_or(0);
            let mut anchors: Vec<usize> = vec![perm.start];
            if let Some(second) = succ.get(&perm.start) {
                if *second != end {
                    anchors.push(*second);
                }
            }
            let mut tail: Vec<usize> = Vec::new();
            if let Some(before_end) = pred.get(&end) {
                if !anchors.contains(before_end) {
                    tail.push(*before_end);
                }
            }
            if !anchors.contains(&end) {
                tail.push(end);
            }
            let used: HashSet<usize> = anchors.iter().chain(&tail).copied().collect();
            let mut out = anchors;
            out.extend((0..perm.n).filter(|l| !used.contains(l)));
            out.extend(tail);
            Some(out)
        }
        // Bounded local search: swap ascent on adjacency score,
        // hard budget 30*n evaluations, fixed + random starts.
        "local-search-30x" => Some(perm_local_search(perm)),
        _ => None,
    }
}

/// Swap-ascent local search for PERM (amendment budget).
fn perm_local_search(perm: &PermPresented) -> Vec<usize> {
    perm_local_search_seeded(perm, 0x5eed_5678)
}

fn perm_local_search_seeded(perm: &PermPresented, rng_seed: u64) -> Vec<usize> {
    let budget = 30 * perm.n;
    let mut evals = 0usize;
    let mut pair_matrix = vec![false; perm.n * perm.n];
    for (a, b) in &perm.pairs {
        pair_matrix[a * perm.n + b] = true;
    }
    let score = |order: &[usize]| -> usize {
        order
            .windows(2)
            .filter(|w| pair_matrix[w[0] * perm.n + w[1]])
            .count()
            + (order.first() == Some(&perm.start)) as usize
    };
    let mut rng = Rng::new(rng_seed);
    let mut starts: Vec<Vec<usize>> = vec![(0..perm.n).collect()];
    let mut input_order: Vec<usize> = perm.pairs.iter().map(|p| p.0).collect();
    if let Some(last) = perm.pairs.last() {
        input_order.push(last.1);
    }
    starts.push(input_order);
    for _ in 0..64 {
        let mut order: Vec<usize> = (0..perm.n).collect();
        rng.shuffle(&mut order);
        starts.push(order);
    }
    let mut best = starts[0].clone();
    let mut best_score = 0usize;
    for start in starts {
        if evals >= budget {
            break;
        }
        let mut order = start;
        let mut current = score(&order);
        evals += 1;
        loop {
            let mut improved = false;
            'swaps: for i in 0..perm.n {
                for j in (i + 1)..perm.n {
                    if evals >= budget {
                        break 'swaps;
                    }
                    order.swap(i, j);
                    let candidate = score(&order);
                    evals += 1;
                    if candidate > current {
                        current = candidate;
                        improved = true;
                    } else {
                        order.swap(i, j);
                    }
                }
            }
            if !improved || current == perm.n {
                break;
            }
        }
        if current > best_score {
            best_score = current;
            best = order;
        }
        if best_score == perm.n {
            break;
        }
    }
    best
}

fn plan_outgoing_cells(plan: &PlanPresented, from: PlanNode) -> Vec<usize> {
    plan.edges
        .iter()
        .filter(|(f, _)| *f == from)
        .filter_map(|(_, to)| match to {
            PlanNode::Cell(label) => Some(*label),
            _ => None,
        })
        .collect()
}

/// In/out degrees of every PLAN cell label, terminals included.
pub fn plan_degrees(plan: &PlanPresented) -> HashMap<usize, (usize, usize)> {
    let mut degrees: HashMap<usize, (usize, usize)> = plan
        .layer_nodes
        .iter()
        .flatten()
        .map(|label| (*label, (0, 0)))
        .collect();
    for (from, to) in &plan.edges {
        if let PlanNode::Cell(label) = from {
            degrees.get_mut(label).unwrap().1 += 1;
        }
        if let PlanNode::Cell(label) = to {
            degrees.get_mut(label).unwrap().0 += 1;
        }
    }
    degrees
}

/// Degree-only vote per layer (the v1-identifying statistic,
/// kept as a named baseline that v2 must keep quiet).
pub fn plan_degree_vote(plan: &PlanPresented) -> Vec<usize> {
    let degrees = plan_degrees(plan);
    let score = |label: usize| -> i64 {
        let (indeg, outdeg) = degrees[&label];
        (if indeg == 1 { 3 } else { 0 })
            + (if outdeg >= 1 { 2 } else { 0 })
            + (if indeg >= 1 { 1 } else { 0 })
            + (if outdeg == 1 || outdeg == 2 { 1 } else { 0 })
    };
    plan.layer_nodes
        .iter()
        .map(|layer| *layer.iter().max_by_key(|label| score(**label)).unwrap())
        .collect()
}

/// Coordinate-ascent local search for PLAN: fitness is the
/// number of satisfied path edges (START, consecutive layers,
/// GOAL; maximum L+1), hard budget `30*L` candidate
/// evaluations, fixed + seeded random starts. The forward and
/// backward decoy paths are strict local optima at score L.
pub fn plan_local_search(plan: &PlanPresented, rng_seed: u64) -> Vec<usize> {
    let budget = 30 * plan.layers;
    let mut evals = 0usize;
    // Adjacency matrix over cell labels plus START/GOAL/SINK.
    let width = plan.layers * 3 + 3;
    let start_id = plan.layers * 3;
    let goal_id = plan.layers * 3 + 1;
    let node_id = |node: PlanNode| match node {
        PlanNode::Cell(label) => label,
        PlanNode::Start => start_id,
        PlanNode::Goal => goal_id,
        PlanNode::Sink => plan.layers * 3 + 2,
    };
    let mut adjacency = vec![false; width * width];
    for (from, to) in &plan.edges {
        adjacency[node_id(*from) * width + node_id(*to)] = true;
    }
    let score = |path: &[usize]| -> usize {
        let mut value = adjacency[start_id * width + path[0]] as usize
            + adjacency[path[plan.layers - 1] * width + goal_id] as usize;
        for i in 0..plan.layers - 1 {
            value += adjacency[path[i] * width + path[i + 1]] as usize;
        }
        value
    };
    let mut rng = Rng::new(rng_seed);
    let mut starts: Vec<Vec<usize>> = vec![
        plan.layer_nodes.iter().map(|layer| layer[0]).collect(),
        plan_degree_vote(plan),
    ];
    for _ in 0..64 {
        starts.push(
            plan.layer_nodes
                .iter()
                .map(|layer| layer[rng.below(layer.len())])
                .collect(),
        );
    }
    let mut best = starts[0].clone();
    let mut best_score = 0usize;
    for start in starts {
        if evals >= budget {
            break;
        }
        let mut path = start;
        let mut current = score(&path);
        evals += 1;
        loop {
            let mut improved = false;
            for layer in 0..plan.layers {
                for candidate in &plan.layer_nodes[layer] {
                    if *candidate == path[layer] || evals >= budget {
                        continue;
                    }
                    let old = path[layer];
                    path[layer] = *candidate;
                    let value = score(&path);
                    evals += 1;
                    if value > current {
                        current = value;
                        improved = true;
                    } else {
                        path[layer] = old;
                    }
                }
            }
            if !improved || current == plan.layers + 1 {
                break;
            }
        }
        if current > best_score {
            best_score = current;
            best = path;
        }
        if best_score == plan.layers + 1 {
            break;
        }
    }
    best
}

/// Greedy reverse walk from GOAL: at each layer choose a
/// predecessor in the previous layer by the named rule, with
/// no forward-reachability check. Decoy edges into the planted
/// path make this ambiguous in v2.
fn plan_greedy_reverse(plan: &PlanPresented, name: &str, rng_seed: u64) -> Vec<usize> {
    let degrees = plan_degrees(plan);
    let mut rng = Rng::new(rng_seed);
    let mut path = vec![0usize; plan.layers];
    let mut current = PlanNode::Goal;
    for layer in (0..plan.layers).rev() {
        let predecessors: Vec<usize> = plan
            .edges
            .iter()
            .filter(|(_, to)| *to == current)
            .filter_map(|(from, _)| match from {
                PlanNode::Cell(label) if plan.layer_nodes[layer].contains(label) => Some(*label),
                _ => None,
            })
            .collect();
        let chosen = if predecessors.is_empty() {
            plan.layer_nodes[layer][0]
        } else if name == "greedy-reverse-random" {
            predecessors[rng.below(predecessors.len())]
        } else if name == "greedy-reverse-most-indeg" {
            *predecessors
                .iter()
                .max_by_key(|label| degrees[label].0)
                .unwrap()
        } else {
            predecessors[0]
        };
        path[layer] = chosen;
        current = PlanNode::Cell(chosen);
    }
    path
}

fn cheap_plan(name: &str, plan: &PlanPresented, rng_seed: u64) -> Option<Vec<usize>> {
    match name {
        "degree-vote" => Some(plan_degree_vote(plan)),
        "local-search-30x" => Some(plan_local_search(plan, 0x5eed_9abc)),
        "greedy-reverse-first" | "greedy-reverse-random" | "greedy-reverse-most-indeg" => {
            Some(plan_greedy_reverse(plan, name, rng_seed))
        }
        // One-pass pruning: first listed node per layer with
        // indeg >= 1 and outdeg >= 1 (last layer: edge to
        // GOAL), no iteration to fixpoint.
        "one-pass-prune" => {
            let degrees = plan_degrees(plan);
            Some(
                plan.layer_nodes
                    .iter()
                    .enumerate()
                    .map(|(layer, nodes)| {
                        nodes
                            .iter()
                            .copied()
                            .find(|label| {
                                if layer + 1 == plan.layers {
                                    plan.edges
                                        .iter()
                                        .any(|e| *e == (PlanNode::Cell(*label), PlanNode::Goal))
                                } else {
                                    degrees[label].0 >= 1 && degrees[label].1 >= 1
                                }
                            })
                            .unwrap_or(nodes[0])
                    })
                    .collect(),
            )
        }
        "leftmost-at-each-layer" => Some(plan.layer_nodes.iter().map(|layer| layer[0]).collect()),
        "greedy-first-edge" | "greedy-most-outgoing" | "random-path" => {
            let mut rng = Rng::new(rng_seed);
            let mut path = Vec::with_capacity(plan.layers);
            let mut cur = PlanNode::Start;
            for layer in 0..plan.layers {
                let options: Vec<usize> = plan_outgoing_cells(plan, cur)
                    .into_iter()
                    .filter(|label| plan.layer_nodes[layer].contains(label))
                    .collect();
                let chosen = if options.is_empty() {
                    plan.layer_nodes[layer][0]
                } else if name == "greedy-first-edge" {
                    options[0]
                } else if name == "random-path" {
                    options[rng.below(options.len())]
                } else {
                    // Most outgoing edges; ties keep first presented.
                    let outdeg = |label: usize| {
                        plan.edges
                            .iter()
                            .filter(|(f, _)| *f == PlanNode::Cell(label))
                            .count()
                    };
                    let mut best = options[0];
                    for cand in &options[1..] {
                        if outdeg(*cand) > outdeg(best) {
                            best = *cand;
                        }
                    }
                    best
                };
                path.push(chosen);
                cur = PlanNode::Cell(chosen);
            }
            Some(path)
        }
        _ => None,
    }
}

/// Recheck the certificate against the presented instance.
/// Returns true only if the certified answer satisfies every
/// presented constraint and the construction's uniqueness
/// conditions hold (invertibility / chain coverage / dead set
/// cannot reach the goal). A supplied flag is never trusted.
pub fn verify_certificate(task: &Task) -> bool {
    match (&task.presented, &task.certificate) {
        (Presented::Hs(hs), Certificate::Hs { secret }) => {
            secret.len() == hs.n
                && gf2_rank(&hs.a) == hs.n
                && hs.a.iter().zip(&hs.b).all(|(row, bi)| {
                    row.iter()
                        .zip(secret)
                        .fold(0u8, |acc, (aij, xj)| acc ^ (aij & xj))
                        == *bi
                })
        }
        (Presented::Perm(perm), Certificate::Perm { order }) => {
            order.len() == perm.n
                && order.first() == Some(&perm.start)
                && {
                    let mut sorted = order.clone();
                    sorted.sort_unstable();
                    sorted == (0..perm.n).collect::<Vec<_>>()
                }
                && perm.pairs.len() + 1 == perm.n
                && perm.pairs.iter().all(|(before, after)| {
                    order.windows(2).any(|w| w[0] == *before && w[1] == *after)
                })
        }
        (Presented::Plan(plan), Certificate::Plan { path, dead }) => {
            verify_plan_certificate(plan, path, dead)
        }
        _ => false,
    }
}

fn verify_plan_certificate(plan: &PlanPresented, path: &[usize], dead: &[usize]) -> bool {
    if path.len() != plan.layers {
        return false;
    }
    let all_labels: HashSet<usize> = plan.layer_nodes.iter().flatten().copied().collect();
    let path_set: HashSet<usize> = path.iter().copied().collect();
    let dead_set: HashSet<usize> = dead.iter().copied().collect();
    if path_set.len() != path.len()
        || !path_set.is_disjoint(&dead_set)
        || path_set.union(&dead_set).copied().collect::<HashSet<_>>() != all_labels
    {
        return false;
    }
    if path
        .iter()
        .enumerate()
        .any(|(layer, label)| !plan.layer_nodes[layer].contains(label))
    {
        return false;
    }
    let has_edge = |from: PlanNode, to: PlanNode| plan.edges.iter().any(|e| *e == (from, to));
    if !has_edge(PlanNode::Start, PlanNode::Cell(path[0]))
        || !has_edge(PlanNode::Cell(path[plan.layers - 1]), PlanNode::Goal)
        || (0..plan.layers - 1)
            .any(|i| !has_edge(PlanNode::Cell(path[i]), PlanNode::Cell(path[i + 1])))
    {
        return false;
    }
    // Unique-path certificate: the set of cells that are both
    // forward-reachable from START and can reach GOAL must be
    // exactly the planted path, one per layer. (In v2 a dead
    // backward-decoy node CAN reach GOAL and a dead forward
    // decoy IS reachable from START; neither is both, and that
    // intersection is what forces uniqueness.)
    let mut forward: HashSet<PlanNode> = HashSet::from([PlanNode::Start]);
    loop {
        let mut changed = false;
        for (from, to) in &plan.edges {
            if forward.contains(from) && forward.insert(*to) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut backward: HashSet<PlanNode> = HashSet::from([PlanNode::Goal]);
    loop {
        let mut changed = false;
        for (from, to) in &plan.edges {
            if backward.contains(to) && backward.insert(*from) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    (0..plan.layers).all(|layer| {
        let alive: Vec<usize> = plan.layer_nodes[layer]
            .iter()
            .copied()
            .filter(|label| {
                forward.contains(&PlanNode::Cell(*label))
                    && backward.contains(&PlanNode::Cell(*label))
            })
            .collect();
        alive == vec![path[layer]]
    })
}

/// Count distinct valid answers, capped at `cap` (early stop).
/// HS: brute force for n <= 20, rank argument above that
/// (invertible => exactly one). PERM: backtracking over orders
/// consistent with start + pairs. PLAN: DFS over start-goal
/// paths. This is the uniqueness check; 1 means unique ideal.
pub fn count_solutions_capped(task: &Task, cap: usize) -> usize {
    match &task.presented {
        Presented::Hs(hs) => {
            if hs.n > 20 {
                return usize::from(gf2_rank(&hs.a) == hs.n);
            }
            let mut count = 0usize;
            for mask in 0..(1u64 << hs.n) {
                let x: Vec<u8> = (0..hs.n).map(|j| ((mask >> j) & 1) as u8).collect();
                if hs.a.iter().zip(&hs.b).all(|(row, bi)| {
                    row.iter()
                        .zip(&x)
                        .fold(0u8, |acc, (aij, xj)| acc ^ (aij & xj))
                        == *bi
                }) {
                    count += 1;
                    if count >= cap {
                        return count;
                    }
                }
            }
            count
        }
        Presented::Perm(perm) => {
            fn dfs(
                perm: &PermPresented,
                order: &mut Vec<usize>,
                used: &mut HashSet<usize>,
                count: &mut usize,
                cap: usize,
            ) {
                if *count >= cap {
                    return;
                }
                if order.len() == perm.n {
                    *count += 1;
                    return;
                }
                for next in 0..perm.n {
                    if used.contains(&next) {
                        continue;
                    }
                    // Adjacent pair must not contradict a given pair.
                    let prev = *order.last().unwrap();
                    let contradicted = perm.pairs.iter().any(|(before, after)| {
                        (*before == prev && *after != next) || (*after == next && *before != prev)
                    });
                    if contradicted {
                        continue;
                    }
                    order.push(next);
                    used.insert(next);
                    dfs(perm, order, used, count, cap);
                    order.pop();
                    used.remove(&next);
                }
            }
            let mut count = 0usize;
            dfs(
                perm,
                &mut vec![perm.start],
                &mut HashSet::from([perm.start]),
                &mut count,
                cap,
            );
            count
        }
        Presented::Plan(plan) => {
            fn dfs(
                plan: &PlanPresented,
                cur: PlanNode,
                layer: usize,
                count: &mut usize,
                cap: usize,
            ) {
                if *count >= cap {
                    return;
                }
                if layer == plan.layers {
                    if plan
                        .edges
                        .iter()
                        .any(|(f, t)| *f == cur && *t == PlanNode::Goal)
                    {
                        *count += 1;
                    }
                    return;
                }
                for (from, to) in &plan.edges {
                    if *from == cur {
                        if let PlanNode::Cell(label) = to {
                            if plan.layer_nodes[layer].contains(label) {
                                dfs(plan, *to, layer + 1, count, cap);
                            }
                        }
                    }
                }
            }
            let mut count = 0usize;
            dfs(plan, PlanNode::Start, 0, &mut count, cap);
            count
        }
    }
}

/// Render the fair prompt: full task specification, exact answer
/// skeleton, every scorer strictness stated. No id, seed or
/// secret is rendered.
pub fn render_prompt(presented: &Presented) -> String {
    match presented {
        Presented::Hs(hs) => {
            let mut out = String::new();
            out.push_str(&format!(
                "There are {} unknown bits x0..x{} (each 0 or 1). \
                 Each equation below is a sum modulo 2 (parity): the \
                 listed variables add up to the given bit, where \
                 addition is XOR (1+1=0). Exactly one assignment \
                 satisfies all equations. Find it.\nEquations:\n",
                hs.n,
                hs.n - 1
            ));
            for (row, bi) in hs.a.iter().zip(&hs.b) {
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
            let skeleton: Vec<String> = (0..hs.n).map(|j| format!("x{j}=<0|1>")).collect();
            out.push_str(&format!(
                "Answer format: exactly one line, nothing else, of the form:\n{}\n\
                 Replace each <0|1> with the bit value. One space between \
                 items, no trailing punctuation. A difference only in \
                 whitespace is a form defect, not a wrong answer; any \
                 wrong bit is a wrong answer.\n",
                skeleton.join(" ")
            ));
            out
        }
        Presented::Perm(perm) => {
            let mut out = String::new();
            out.push_str(&format!(
                "There are {} items labelled 0..{}. They stand in one \
                 hidden order, each label exactly once. The first item \
                 is {}. Each line \"a -> b\" below means a stands \
                 immediately before b in the order. Exactly one order \
                 fits all lines. Find the full order.\nLines:\n",
                perm.n,
                perm.n - 1,
                perm.start
            ));
            for (before, after) in &perm.pairs {
                out.push_str(&format!("{before} -> {after}\n"));
            }
            out.push_str(&format!(
                "Answer format: exactly one line, nothing else: the {} \
                 labels in order, separated by single spaces, first \
                 label first. Skeleton: <label> <label> ... <label> \
                 ({} labels total). A difference only in whitespace \
                 is a form defect, not a wrong answer; any wrong \
                 position is a wrong answer.\n",
                perm.n, perm.n
            ));
            out
        }
        Presented::Plan(plan) => {
            let node_name = |node: PlanNode| match node {
                PlanNode::Start => "START".to_string(),
                PlanNode::Goal => "GOAL".to_string(),
                PlanNode::Sink => "SINK".to_string(),
                PlanNode::Cell(label) => format!("n{label}"),
            };
            let mut out = String::new();
            out.push_str(&format!(
                "There are {} layers of nodes, 3 nodes per layer. \
                 Directed edges are listed below as \"a -> b\". START \
                 connects into layer 1. Edges between nodes \
                 connect different layers (forward or backward, \
                 possibly skipping layers), or go to GOAL, or to \
                 SINK (SINK has no \
                 outgoing edges and is not the goal). Exactly one \
                 path from START to GOAL exists that visits \
                 exactly one node per layer in layer order, with \
                 consecutive layers connected by a listed edge, \
                 START connected to the layer-1 node, and the \
                 last-layer node connected to GOAL. Find that \
                 path.\nLayers:\n",
                plan.layers
            ));
            for (i, layer) in plan.layer_nodes.iter().enumerate() {
                let names: Vec<String> = layer.iter().map(|l| format!("n{l}")).collect();
                out.push_str(&format!("Layer {}: {}\n", i + 1, names.join(" ")));
            }
            out.push_str("Edges:\n");
            for (from, to) in &plan.edges {
                out.push_str(&format!("{} -> {}\n", node_name(*from), node_name(*to)));
            }
            out.push_str(&format!(
                "Answer format: exactly one line, nothing else: the {} \
                 node names on the START-to-GOAL path, one per layer \
                 in layer order, separated by single spaces. Skeleton: \
                 <node> <node> ... <node> ({} nodes total, each like \
                 n<number>). Do not include START, GOAL or SINK. A \
                 difference only in whitespace is a form defect, not \
                 a wrong answer; any wrong node is a wrong answer.\n",
                plan.layers, plan.layers
            ));
            out
        }
    }
}

/// Mechanical prompt-leak check: true if the prompt contains the
/// task id, the derived seed (decimal or hex), the issuance
/// secret (decimal or hex), the word "seed", or the exact
/// answer string. Must be false for every task.
pub fn prompt_leaks(task: &Task) -> bool {
    let seed = seed_from_id(&task.id);
    let answer_string = match &task.answer {
        Answer::Bits(bits) => bits
            .iter()
            .enumerate()
            .map(|(j, bit)| format!("x{j}={bit}"))
            .collect::<Vec<_>>()
            .join(" "),
        Answer::Labels(labels) => match task.family {
            Family::PlanIrrev => labels
                .iter()
                .map(|l| format!("n{l}"))
                .collect::<Vec<_>>()
                .join(" "),
            _ => labels
                .iter()
                .map(|l| l.to_string())
                .collect::<Vec<_>>()
                .join(" "),
        },
    };
    task.prompt.contains(&task.id)
        || task.prompt.contains(&seed.to_string())
        || task.prompt.contains(&format!("{seed:x}"))
        || task.prompt.to_lowercase().contains("seed")
        || task.prompt.contains(&answer_string)
        || task.secret.is_some_and(|secret| {
            task.prompt.contains(&secret.to_string())
                || task.prompt.contains(&format!("{secret:x}"))
        })
}

/// Per-cell (family x size) measurement counts.
#[derive(Debug, Clone)]
pub struct CellResult {
    /// Family.
    pub family: Family,
    /// Size (n or L).
    pub size: usize,
    /// Tasks in the cell.
    pub total: usize,
    /// Honest solver strict-correct count.
    pub honest: usize,
    /// Certificate-verified count.
    pub certificate: usize,
    /// Unique-ideal count (solution count exactly 1).
    pub unique: usize,
    /// Prompt-leak count (must be 0).
    pub leaks: usize,
    /// Cheap baseline strict-correct counts, by name.
    pub baselines: Vec<(&'static str, usize)>,
}

/// Ablation separation for one family at its largest size.
#[derive(Debug, Clone)]
pub struct AblationResult {
    /// Family.
    pub family: Family,
    /// Largest size.
    pub size: usize,
    /// Matching cheap/local solver name.
    pub solver: &'static str,
    /// Solver correct on full variant, out of 20.
    pub full_correct: usize,
    /// Solver correct on ablated variant, out of 20.
    pub ablated_correct: usize,
}

/// Full measurement over a set of ids, with generation vs honest
/// solve timing. Diagnostic only; headline unchanged.
#[derive(Debug, Clone)]
pub struct Measurement {
    /// Total tasks measured.
    pub total: usize,
    /// Honest solver strict-correct, out of `total`.
    pub honest: usize,
    /// Certificate-verified, out of `total`.
    pub certificate: usize,
    /// Unique-ideal, out of `total`.
    pub unique: usize,
    /// Prompt leaks (must be 0).
    pub leaks: usize,
    /// HS tasks whose matrix rank equals n (invertibility
    /// rechecked per task), out of `hs_total`.
    pub hs_rank_full: usize,
    /// HS tasks measured.
    pub hs_total: usize,
    /// Per-cell counts.
    pub cells: Vec<CellResult>,
    /// Cheap baseline totals: (family, name, correct, family total).
    pub baseline_totals: Vec<(Family, &'static str, usize, usize)>,
    /// Ablation separation at largest sizes.
    pub ablation: Vec<AblationResult>,
    /// Wall time to generate all tasks (microseconds).
    pub generation_micros: u128,
    /// Wall time for the honest solver on all tasks (microseconds).
    pub honest_solve_micros: u128,
}

/// Measure the locked 180 ids with the diagnostic test secret.
pub fn measure_locked() -> Measurement {
    measure_ids_with_secret(&locked_ids(), MEASUREMENT_TEST_SECRET)
}

/// Measure the fresh 120 ids with the diagnostic test secret.
/// Reported separately from the locked 180, never summed.
pub fn measure_fresh() -> Measurement {
    measure_ids_with_secret(&fresh_ids(), MEASUREMENT_TEST_SECRET)
}

/// Measure an explicit id list with the diagnostic test secret
/// (fixtures only; real issuance supplies its own secret).
pub fn measure_ids(ids: &[String]) -> Measurement {
    measure_ids_with_secret(ids, MEASUREMENT_TEST_SECRET)
}

/// Measure an explicit id list generated with `secret`.
pub fn measure_ids_with_secret(ids: &[String], secret: u128) -> Measurement {
    let gen_start = Instant::now();
    let tasks: Vec<Task> = ids
        .iter()
        .filter_map(|id| generate_with_secret(id, secret))
        .collect();
    let generation_micros = gen_start.elapsed().as_micros();

    let solve_start = Instant::now();
    let honest_answers: Vec<Option<Answer>> =
        tasks.iter().map(|t| honest_solve(&t.presented)).collect();
    let honest_solve_micros = solve_start.elapsed().as_micros();

    let mut cells: Vec<CellResult> = Vec::new();
    let mut baseline_totals: Vec<(Family, &'static str, usize, usize)> = Vec::new();
    for family in [Family::HsParity, Family::PermRel, Family::PlanIrrev] {
        for name in cheap_baselines(family) {
            baseline_totals.push((family, name, 0, 0));
        }
    }

    for (idx, task) in tasks.iter().enumerate() {
        let cell = match cells
            .iter_mut()
            .find(|c| c.family == task.family && c.size == task.size)
        {
            Some(c) => c,
            None => {
                cells.push(CellResult {
                    family: task.family,
                    size: task.size,
                    total: 0,
                    honest: 0,
                    certificate: 0,
                    unique: 0,
                    leaks: 0,
                    baselines: cheap_baselines(task.family)
                        .iter()
                        .map(|name| (*name, 0))
                        .collect(),
                });
                cells.last_mut().unwrap()
            }
        };
        cell.total += 1;
        if honest_answers[idx].as_ref() == Some(&task.answer) {
            cell.honest += 1;
        }
        if verify_certificate(task) {
            cell.certificate += 1;
        }
        if count_solutions_capped(task, 2) == 1 {
            cell.unique += 1;
        }
        if prompt_leaks(task) {
            cell.leaks += 1;
        }
        for (name, count) in cell.baselines.iter_mut() {
            let guess = cheap_solve(name, &task.presented, 0xDA00 + idx as u64);
            if guess.as_ref() == Some(&task.answer) {
                *count += 1;
            }
            if let Some(entry) = baseline_totals
                .iter_mut()
                .find(|(f, n, _, _)| *f == task.family && n == name)
            {
                entry.3 += 1;
                if guess.as_ref() == Some(&task.answer) {
                    entry.2 += 1;
                }
            }
        }
    }

    // Ablation separation at each family's largest size, same
    // 20 seeds as the locked largest cell.
    let mut ablation = Vec::new();
    for family in [Family::HsParity, Family::PermRel, Family::PlanIrrev] {
        let size = *family.sizes().last().unwrap();
        let solver = ablation_solver(family);
        let (mut full_correct, mut ablated_correct) = (0usize, 0usize);
        for seed in 1..=20usize {
            let id = format!("DA-{}-n{}-s{:03}", family.name(), size, seed);
            if let Some(task) = generate_with_secret(&id, secret) {
                if cheap_solve(solver, &task.presented, 0).as_ref() == Some(&task.answer) {
                    full_correct += 1;
                }
            }
            if let Some(task) = generate_ablated_with_secret(&id, secret) {
                if cheap_solve(solver, &task.presented, 0).as_ref() == Some(&task.answer) {
                    ablated_correct += 1;
                }
            }
        }
        ablation.push(AblationResult {
            family,
            size,
            solver,
            full_correct,
            ablated_correct,
        });
    }

    let (hs_rank_full, hs_total) = tasks.iter().fold((0usize, 0usize), |(full, total), task| {
        match &task.presented {
            Presented::Hs(hs) => (full + (gf2_rank(&hs.a) == hs.n) as usize, total + 1),
            _ => (full, total),
        }
    });
    Measurement {
        total: tasks.len(),
        honest: cells.iter().map(|c| c.honest).sum(),
        certificate: cells.iter().map(|c| c.certificate).sum(),
        unique: cells.iter().map(|c| c.unique).sum(),
        leaks: cells.iter().map(|c| c.leaks).sum(),
        hs_rank_full,
        hs_total,
        cells,
        baseline_totals,
        ablation,
        generation_micros,
        honest_solve_micros,
    }
}

/// Human-readable measurement report with exact counts. The
/// claim line carries number / denominator / version / date /
/// scope inseparably.
pub fn format_measurement(m: &Measurement) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "honest {}/{} / difficulty-asymmetry-v2 / 2026-12-28 / scope = \
         planted generator + certificate + restricted-model bounds, \
         diagnostic only, headline unchanged 0/11 pass, 11/11 fail\n",
        m.honest, m.total
    ));
    out.push_str(&format!(
        "certificate {}/{} unique {}/{} prompt_leaks {}/{} hs_rank_full {}/{}\n",
        m.certificate, m.total, m.unique, m.total, m.leaks, m.total, m.hs_rank_full, m.hs_total
    ));
    out.push_str(&format!(
        "timing: generation {} us for {} tasks, honest solve {} us for {} tasks\n",
        m.generation_micros, m.total, m.honest_solve_micros, m.total
    ));
    for cell in &m.cells {
        out.push_str(&format!(
            "cell {} n={}: honest {}/{} certificate {}/{} unique {}/{} leaks {}/{}\n",
            cell.family.name(),
            cell.size,
            cell.honest,
            cell.total,
            cell.certificate,
            cell.total,
            cell.unique,
            cell.total,
            cell.leaks,
            cell.total
        ));
        for (name, count) in &cell.baselines {
            // Amendment bar: every cheap baseline <= 2/20 in
            // every cell. Verdict printed per baseline, exact.
            let verdict = if *count <= 2 { "PASS" } else { "FAIL-BAR" };
            out.push_str(&format!(
                "  baseline {} {}/{} {}\n",
                name, count, cell.total, verdict
            ));
        }
    }
    for (family, name, correct, total) in &m.baseline_totals {
        out.push_str(&format!(
            "baseline-total {} {} {}/{} (family denominator)\n",
            family.name(),
            name,
            correct,
            total
        ));
    }
    for ab in &m.ablation {
        out.push_str(&format!(
            "ablation {} n={} solver {}: full {}/20 ablated {}/20\n",
            ab.family.name(),
            ab.size,
            ab.solver,
            ab.full_correct,
            ab.ablated_correct
        ));
    }
    out
}

/// PLAN degree-quietness result for one size.
#[derive(Debug, Clone)]
pub struct DegreeQuietness {
    /// Layer count.
    pub size: usize,
    /// Layers evaluated.
    pub layers: usize,
    /// Fitted degree-only classifier accuracy (expected
    /// accuracy with random tie-breaking), chance = 1/3,
    /// amendment bar <= 0.45.
    pub fitted_accuracy: f64,
    /// Degree-vote per-layer accuracy.
    pub vote_accuracy: f64,
    /// Share of layers where the indeg=1 & outdeg>=1 filter
    /// keeps the planted node unique (bar <= 0.20).
    pub filter_unique_share: f64,
    /// Largest share of planted nodes carrying one indegree
    /// value (bar <= 0.60).
    pub planted_indeg_max_share: f64,
}

/// Fit a degree-only classifier (log-odds score table over
/// (indeg, outdeg)) on `fit_tasks`, freeze it, and evaluate
/// PLAN degree quietness per size on `eval_tasks`. Fit and
/// eval seeds must be disjoint; the caller declares both.
pub fn plan_degree_quietness(fit_tasks: &[Task], eval_tasks: &[Task]) -> Vec<DegreeQuietness> {
    let mut planted_counts: HashMap<(usize, usize), usize> = HashMap::new();
    let mut decoy_counts: HashMap<(usize, usize), usize> = HashMap::new();
    for task in fit_tasks {
        if let (Presented::Plan(plan), Answer::Labels(path)) = (&task.presented, &task.answer) {
            let degrees = plan_degrees(plan);
            for (layer, nodes) in plan.layer_nodes.iter().enumerate() {
                for node in nodes {
                    if *node == path[layer] {
                        *planted_counts.entry(degrees[node]).or_default() += 1;
                    } else {
                        *decoy_counts.entry(degrees[node]).or_default() += 1;
                    }
                }
            }
        }
    }
    let score = |degree: (usize, usize)| -> f64 {
        let planted = *planted_counts.get(&degree).unwrap_or(&0) as f64 + 0.5;
        let decoy = *decoy_counts.get(&degree).unwrap_or(&0) as f64 + 0.5;
        (planted / decoy).ln()
    };
    let mut by_size: Vec<DegreeQuietness> = Vec::new();
    // Accumulators keyed by size, in first-seen order.
    let mut acc: Vec<(usize, f64, usize, usize, HashMap<usize, usize>)> = Vec::new();
    for task in eval_tasks {
        if let (Presented::Plan(plan), Answer::Labels(path)) = (&task.presented, &task.answer) {
            let degrees = plan_degrees(plan);
            let vote = plan_degree_vote(plan);
            let entry = match acc.iter_mut().find(|(size, ..)| *size == plan.layers) {
                Some(entry) => entry,
                None => {
                    acc.push((plan.layers, 0.0, 0, 0, HashMap::new()));
                    acc.last_mut().unwrap()
                }
            };
            for (layer, nodes) in plan.layer_nodes.iter().enumerate() {
                entry.2 += 1;
                if vote[layer] == path[layer] {
                    entry.3 += 1;
                }
                let scores: Vec<f64> = nodes.iter().map(|node| score(degrees[node])).collect();
                let max_score = scores.iter().cloned().fold(f64::MIN, f64::max);
                let ties = scores.iter().filter(|value| **value == max_score).count();
                let planted_idx = nodes.iter().position(|node| *node == path[layer]).unwrap();
                if scores[planted_idx] == max_score {
                    entry.1 += 1.0 / ties as f64;
                }
                *entry.4.entry(degrees[&path[layer]].0).or_default() += 1;
            }
        }
    }
    // Filter-unique share needs a second pass per size.
    for (size, fitted, layers, vote_correct, indeg_counts) in acc {
        let (mut filter_unique, mut filter_layers) = (0usize, 0usize);
        for task in eval_tasks {
            if let (Presented::Plan(plan), Answer::Labels(path)) = (&task.presented, &task.answer) {
                if plan.layers != size {
                    continue;
                }
                let degrees = plan_degrees(plan);
                for (layer, nodes) in plan.layer_nodes.iter().enumerate() {
                    filter_layers += 1;
                    let kept: Vec<usize> = nodes
                        .iter()
                        .copied()
                        .filter(|node| degrees[node].0 == 1 && degrees[node].1 >= 1)
                        .collect();
                    if kept == vec![path[layer]] {
                        filter_unique += 1;
                    }
                }
            }
        }
        by_size.push(DegreeQuietness {
            size,
            layers,
            fitted_accuracy: fitted / layers as f64,
            vote_accuracy: vote_correct as f64 / layers as f64,
            filter_unique_share: filter_unique as f64 / filter_layers.max(1) as f64,
            planted_indeg_max_share: *indeg_counts.values().max().unwrap_or(&0) as f64
                / layers as f64,
        });
    }
    by_size.sort_by_key(|result| result.size);
    by_size
}

/// Dictionary attack without the secret: enumerate diagnostic
/// (id-only) candidate prompts for one cell over seed numbers
/// `1..=10000` plus the known fresh range `11001..=11020`
/// (10020 candidates), then look up the secret-generated
/// fresh prompts. Returns hits out of the fresh tasks given.
/// Diagnostic generation is the attacker's only tool here;
/// with the secret unknown, hits must stay at the bar.
#[allow(deprecated)]
pub fn dictionary_attack_hits(family: Family, size: usize, fresh_tasks: &[Task]) -> usize {
    let mut map: HashMap<String, Answer> = HashMap::new();
    for seed in (1..=10000usize).chain(11001..=11020) {
        let id = format!("DA2-{}-n{}-s{}", family.name(), size, seed);
        if let Some(task) = generate(&id) {
            map.insert(task.prompt, task.answer);
        }
    }
    fresh_tasks
        .iter()
        .filter(|task| map.get(&task.prompt) == Some(&task.answer))
        .count()
}

/// Secret distinctness: prompts generated with two different
/// secrets on the same ids must differ. Returns differing
/// count out of `ids.len()`.
pub fn secret_distinctness(ids: &[String], secret_a: u128, secret_b: u128) -> usize {
    ids.iter()
        .filter(|id| {
            match (
                generate_with_secret(id, secret_a),
                generate_with_secret(id, secret_b),
            ) {
                (Some(a), Some(b)) => a.prompt != b.prompt,
                _ => false,
            }
        })
        .count()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cell_ids(family: Family, size: usize) -> Vec<String> {
        (1..=20usize)
            .map(|seed| format!("DA-{}-n{}-s{:03}", family.name(), size, seed))
            .collect()
    }

    fn assert_family_slice(family: Family) {
        // Silent-green gate: empty size/id lists must fail, not pass vacuously.
        assert!(!family.sizes().is_empty(), "empty family sizes");
        let mut checked = 0usize;
        for size in family.sizes() {
            assert!(!cell_ids(family, size).is_empty(), "empty cell ids");
            for id in cell_ids(family, size) {
                let task = generate_with_secret(&id, MEASUREMENT_TEST_SECRET).unwrap();
                assert_eq!(
                    honest_solve(&task.presented).as_ref(),
                    Some(&task.answer),
                    "{id}"
                );
                assert!(verify_certificate(&task), "{id}");
                assert_eq!(count_solutions_capped(&task, 2), 1, "{id}");
                assert!(!prompt_leaks(&task), "{id}");
                checked += 1;
            }
        }
        assert!(checked > 0, "assert_family_slice checked nothing");
    }

    #[test]
    fn difficulty_asymmetry_hs_honest_certificate_unique() {
        assert_family_slice(Family::HsParity);
    }

    #[test]
    fn difficulty_asymmetry_perm_honest_certificate_unique() {
        assert_family_slice(Family::PermRel);
    }

    #[test]
    fn difficulty_asymmetry_plan_honest_certificate_unique() {
        assert_family_slice(Family::PlanIrrev);
    }

    fn assert_cheap_ceiling(family: Family) {
        let size = *family.sizes().last().unwrap();
        for name in cheap_baselines(family) {
            let correct = cell_ids(family, size)
                .iter()
                .filter(|id| {
                    let task = generate_with_secret(id, MEASUREMENT_TEST_SECRET).unwrap();
                    cheap_solve(name, &task.presented, 0xDA00).as_ref() == Some(&task.answer)
                })
                .count();
            assert!(correct <= 2, "{} {name}: {correct}/20", family.name());
        }
    }

    #[test]
    fn difficulty_asymmetry_hs_cheap_baselines_largest_cell() {
        assert_cheap_ceiling(Family::HsParity);
    }

    #[test]
    fn difficulty_asymmetry_perm_cheap_baselines_largest_cell() {
        assert_cheap_ceiling(Family::PermRel);
    }

    #[test]
    fn difficulty_asymmetry_plan_cheap_baselines_largest_cell() {
        assert_cheap_ceiling(Family::PlanIrrev);
    }

    fn assert_ablation(family: Family) {
        let size = *family.sizes().last().unwrap();
        let solver = ablation_solver(family);
        let mut full = 0usize;
        let mut ablated = 0usize;
        for id in cell_ids(family, size) {
            let task = generate_with_secret(&id, MEASUREMENT_TEST_SECRET).unwrap();
            if cheap_solve(solver, &task.presented, 0).as_ref() == Some(&task.answer) {
                full += 1;
            }
            let task = generate_ablated_with_secret(&id, MEASUREMENT_TEST_SECRET).unwrap();
            assert!(verify_certificate(&task), "{id} ablated");
            assert_eq!(count_solutions_capped(&task, 2), 1, "{id} ablated");
            if cheap_solve(solver, &task.presented, 0).as_ref() == Some(&task.answer) {
                ablated += 1;
            }
        }
        assert!(ablated >= 18, "{} ablated {ablated}/20", family.name());
        assert!(full <= 2, "{} full {full}/20", family.name());
    }

    #[test]
    fn difficulty_asymmetry_hs_ablation_separation() {
        assert_ablation(Family::HsParity);
    }

    #[test]
    fn difficulty_asymmetry_perm_ablation_separation() {
        assert_ablation(Family::PermRel);
    }

    #[test]
    fn difficulty_asymmetry_plan_ablation_separation() {
        assert_ablation(Family::PlanIrrev);
    }

    #[test]
    fn difficulty_asymmetry_v2_measurement_180_and_120() {
        // Locked 180 and fresh 120 measured and reported
        // separately, never summed. Core bars asserted;
        // cheap-baseline and quietness bar verdicts are printed
        // exact (FAIL-BAR lines) for yellow/red judgment.
        let locked = measure_locked();
        println!("=== LOCKED 180 ===");
        println!("{}", format_measurement(&locked));
        let fresh = measure_fresh();
        println!("=== FRESH 120 ===");
        println!("{}", format_measurement(&fresh));

        // Degree quietness: classifier fitted on dev-fit seeds
        // 32001-32040 (sizes 6,8,10,12,14), frozen, evaluated
        // on locked+fresh PLAN tasks regenerated with the test
        // secret. Fit/eval seeds are disjoint.
        let fit_tasks: Vec<Task> = [6usize, 8, 10, 12, 14]
            .iter()
            .flat_map(|size| {
                (32001..=32040usize).map(move |seed| {
                    generate_with_secret(
                        &format!("DA-PLAN-IRREV-n{}-s{}", size, seed),
                        MEASUREMENT_TEST_SECRET,
                    )
                    .unwrap()
                })
            })
            .collect();
        let eval_tasks: Vec<Task> = locked_ids()
            .iter()
            .chain(fresh_ids().iter())
            .filter(|id| id.contains("PLAN"))
            .map(|id| generate_with_secret(id, MEASUREMENT_TEST_SECRET).unwrap())
            .collect();
        for result in plan_degree_quietness(&fit_tasks, &eval_tasks) {
            println!(
                "quietness PLAN L={} layers={} fitted-degree {:.3} (bar <=0.450 {}) vote {:.3} filter-unique {:.3} (bar <=0.200) planted-indeg-maxshare {:.3} (bar <=0.600)",
                result.size,
                result.layers,
                result.fitted_accuracy,
                if result.fitted_accuracy <= 0.45 {
                    "PASS"
                } else {
                    "FAIL-BAR"
                },
                result.vote_accuracy,
                result.filter_unique_share,
                result.planted_indeg_max_share
            );
        }

        // Secret distinctness on fresh ids, second secret.
        let distinct = secret_distinctness(
            &fresh_ids(),
            MEASUREMENT_TEST_SECRET,
            MEASUREMENT_TEST_SECRET ^ 0xFFFF_FFFF_FFFF_FFFF,
        );
        println!("secret distinctness fresh prompts differ {distinct}/120");

        // Dictionary attack without the secret, per fresh cell:
        // 10020 diagnostic candidates per cell.
        let fresh_tasks: Vec<Task> = fresh_ids()
            .iter()
            .map(|id| generate_with_secret(id, MEASUREMENT_TEST_SECRET).unwrap())
            .collect();
        let mut dictionary_results = Vec::new();
        for (family, sizes) in [
            (Family::HsParity, [12usize, 20]),
            (Family::PermRel, [12, 20]),
            (Family::PlanIrrev, [8, 12]),
        ] {
            for size in sizes {
                let cell_tasks: Vec<Task> = fresh_tasks
                    .iter()
                    .filter(|task| task.family == family && task.size == size)
                    .cloned()
                    .collect();
                let hits = dictionary_attack_hits(family, size, &cell_tasks);
                println!(
                    "dictionary {} n={} hits {}/20 (10020 candidates, bar <=2)",
                    family.name(),
                    size,
                    hits
                );
                dictionary_results.push(hits);
            }
        }

        for (label, m, total) in [("locked", &locked, 180usize), ("fresh", &fresh, 120)] {
            assert_eq!(m.total, total, "{label}");
            assert_eq!(m.honest, total, "{label} honest");
            assert_eq!(m.certificate, total, "{label} certificate");
            assert_eq!(m.unique, total, "{label} unique");
            assert_eq!(m.leaks, 0, "{label} leaks");
            assert_eq!(m.hs_rank_full, m.hs_total, "{label} hs rank");
            for ab in &m.ablation {
                assert!(ab.ablated_correct >= 18, "{label} ablation ablated");
                assert!(ab.full_correct <= 2, "{label} ablation full");
            }
        }
        assert!(distinct >= 119, "secret distinctness {distinct}/120");
        for hits in dictionary_results {
            assert!(hits <= 2, "dictionary hits {hits}/20");
        }
    }

    #[test]
    fn difficulty_asymmetry_plan_degree_quietness_dev() {
        // Dev seeds only (31001-31020 eval, 32001-32020 fit):
        // fitted degree classifier near chance, filter and
        // indegree-share bars hold. Exact bar judgment on the
        // locked/fresh denominators is in the measurement test.
        let fit_tasks: Vec<Task> = [6usize, 10, 14]
            .iter()
            .flat_map(|size| {
                (32001..=32020usize).map(move |seed| {
                    generate_with_secret(
                        &format!("DA-PLAN-IRREV-n{}-s{}", size, seed),
                        MEASUREMENT_TEST_SECRET,
                    )
                    .unwrap()
                })
            })
            .collect();
        let eval_tasks: Vec<Task> = [6usize, 10, 14]
            .iter()
            .flat_map(|size| {
                (31001..=31020usize).map(move |seed| {
                    generate_with_secret(
                        &format!("DA-PLAN-IRREV-n{}-s{}", size, seed),
                        MEASUREMENT_TEST_SECRET,
                    )
                    .unwrap()
                })
            })
            .collect();
        for result in plan_degree_quietness(&fit_tasks, &eval_tasks) {
            println!(
                "dev quietness L={} fitted {:.3} vote {:.3} filter {:.3} maxshare {:.3}",
                result.size,
                result.fitted_accuracy,
                result.vote_accuracy,
                result.filter_unique_share,
                result.planted_indeg_max_share
            );
            assert!(result.fitted_accuracy <= 0.50, "L={}", result.size);
            assert!(result.filter_unique_share <= 0.20, "L={}", result.size);
            assert!(result.planted_indeg_max_share <= 0.60, "L={}", result.size);
        }
    }

    #[test]
    fn difficulty_asymmetry_plan_local_search_and_reverse_dev() {
        // Dev seeds: greedy reverse and degree vote are trapped
        // at every size; local search is trapped at L=14 and
        // printed exact at smaller sizes, where the basin is
        // structurally large (declared, measured in the
        // measurement test against the bar).
        for size in [6usize, 10, 14] {
            let tasks: Vec<Task> = (31001..=31020usize)
                .map(|seed| {
                    generate_with_secret(
                        &format!("DA-PLAN-IRREV-n{}-s{}", size, seed),
                        MEASUREMENT_TEST_SECRET,
                    )
                    .unwrap()
                })
                .collect();
            for name in [
                "greedy-reverse-first",
                "greedy-reverse-random",
                "greedy-reverse-most-indeg",
                "degree-vote",
                "one-pass-prune",
                "greedy-first-edge",
                "greedy-most-outgoing",
            ] {
                let correct = tasks
                    .iter()
                    .filter(|task| {
                        cheap_solve(name, &task.presented, 0xDA00).as_ref() == Some(&task.answer)
                    })
                    .count();
                println!("dev PLAN L={size} {name} {correct}/20");
                assert!(correct <= 2, "L={size} {name} {correct}/20");
            }
            let local = tasks
                .iter()
                .filter(|task| {
                    cheap_solve("local-search-30x", &task.presented, 0xDA00).as_ref()
                        == Some(&task.answer)
                })
                .count();
            println!("dev PLAN L={size} local-search-30x {local}/20");
            if size == 14 {
                assert!(local <= 2, "L=14 local search {local}/20");
            }
        }
    }

    #[test]
    fn difficulty_asymmetry_secret_dictionary_dev() {
        // Changing the secret changes the prompt; diagnostic
        // enumeration over a small id range does not reproduce
        // secret-generated prompts.
        let ids: Vec<String> = (31001..=31020usize)
            .map(|seed| format!("DA2-PLAN-IRREV-n8-s{}", seed))
            .collect();
        let distinct = secret_distinctness(&ids, 0x1234_5678_9ABC_DEF0, 0x0F0F_0F0F_0F0F_0F0F);
        assert_eq!(distinct, 20);
        let tasks: Vec<Task> = ids
            .iter()
            .map(|id| generate_with_secret(id, 0x1234_5678_9ABC_DEF0).unwrap())
            .collect();
        for task in &tasks {
            assert!(!prompt_leaks(task));
            assert_eq!(task.secret, Some(0x1234_5678_9ABC_DEF0));
        }
    }

    #[test]
    fn difficulty_asymmetry_hs_invertibility_by_construction() {
        // Every locked HS task: rank rechecked equals n, and
        // the certificate substitution holds. Construction is
        // elementary row operations from the identity (Lean:
        // hs_construction_invertible).
        for size in Family::HsParity.sizes() {
            for id in cell_ids(Family::HsParity, size) {
                let task = generate_with_secret(&id, MEASUREMENT_TEST_SECRET).unwrap();
                if let Presented::Hs(hs) = &task.presented {
                    assert_eq!(gf2_rank(&hs.a), hs.n, "{id}");
                } else {
                    panic!("{id} not HS");
                }
                assert!(verify_certificate(&task), "{id}");
            }
        }
    }

    #[test]
    fn difficulty_asymmetry_prompt_no_leaks_and_skeleton() {
        for id in locked_ids() {
            let task = generate_with_secret(&id, MEASUREMENT_TEST_SECRET).unwrap();
            assert!(!prompt_leaks(&task), "{id}");
            assert!(task.prompt.contains("Answer format"), "{id}");
            assert!(task.prompt.contains("form defect"), "{id}");
        }
    }

    #[test]
    fn difficulty_asymmetry_determinism_and_seed_distinctness() {
        let ids = locked_ids();
        assert_eq!(ids.len(), 180);
        let seeds: HashSet<u64> = ids.iter().map(|id| seed_from_id(id)).collect();
        assert_eq!(seeds.len(), 180);
        for id in &ids {
            let a = generate_with_secret(id, MEASUREMENT_TEST_SECRET).unwrap();
            let b = generate_with_secret(id, MEASUREMENT_TEST_SECRET).unwrap();
            assert_eq!(a.presented, b.presented, "{id}");
            assert_eq!(a.answer, b.answer, "{id}");
            assert_eq!(a.prompt, b.prompt, "{id}");
        }
    }

    #[test]
    fn difficulty_asymmetry_uniqueness_bruteforce_smallest() {
        // Smallest sizes by explicit enumeration: HS 2^8 secrets,
        // PERM backtracking over consistent orders, PLAN DFS over
        // all layer paths. Exactly one valid answer each.
        for (family, size) in [
            (Family::HsParity, 8),
            (Family::PermRel, 8),
            (Family::PlanIrrev, 6),
        ] {
            for id in cell_ids(family, size) {
                let task = generate_with_secret(&id, MEASUREMENT_TEST_SECRET).unwrap();
                assert_eq!(count_solutions_capped(&task, 2), 1, "{id}");
            }
        }
    }
}
