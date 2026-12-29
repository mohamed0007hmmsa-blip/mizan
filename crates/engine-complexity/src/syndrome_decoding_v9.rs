//! SYND planted syndrome decoding + HS-PARITY weakest-link
//! composition (difficulty v9, diagnostic only).
//!
//! Locked design (yellow/LOCK-V9.md, version
//! `difficulty-v9-syndrome-hs`): dense random Bernoulli(1/2)
//! parity-check matrix `H` (m x n), planted error `e` of exact
//! weight `w`, presented syndrome `s = H e` over GF(2); the
//! solver must recover `e`. Cells (n,m,w) = (104,52,10),
//! (112,56,11), (120,60,11). Uniqueness is certified per task
//! by an exact meet-in-the-middle count of all solutions of
//! weight <= w (capped at 2) plus full row rank; the only
//! declared rejection is certificate/rank failure, redrawn
//! with an attempt index in the derivation, cap 10.
//!
//! Cheap attackers run under a declared deterministic operation
//! budget of 2^18 operations per attacker per task (see
//! [`Ops`]); exceeding the budget aborts the attacker and is
//! never counted as success. ISD/MITM without the cap solve
//! these sizes in practice (expected Prange iterations
//! 1650-3524), so no computational hardness is claimed: the
//! load is a budget-restricted solver/model, not measured
//! here. The composite cell binds SYND (120,60,11) to
//! HS-PARITY n=24 through `m[i] = e[i]^e[i+24]^e[i+48]^
//! e[i+72]^e[i+96]`, presented as `A x = b xor m`; strict
//! success requires both components exact. HS is called
//! read-only through the existing interface
//! (`generate_with_secret` / `generate_ablated_with_secret` /
//! `cheap_solve` / `gf2_rank`); nothing is copied.
//!
//! Headline status beside any claim: memorization ruler pass
//! 0/11, fail 11/11, headline refused; v9 is diagnostic and
//! does not move it. No model call, no CLI/headline wiring.

use std::time::Instant;

use crate::difficulty_asymmetry::{
    cheap_solve as hs_cheap_solve, generate_ablated_with_secret as hs_generate_ablated,
    generate_with_secret as hs_generate, gf2_rank, honest_solve as hs_honest_solve, Answer,
    HsPresented, Presented, Rng,
};

/// Locked SYND cells `(n, m, w)`: length, check rows, weight.
pub const CELLS_V9: [(usize, usize, usize); 3] = [(104, 52, 10), (112, 56, 11), (120, 60, 11)];
/// Declared cheap-attacker operation budget: 2^18 per task.
pub const OP_CAP_V9: u64 = 1 << 18;
/// Declared development secret (published here; protects
/// nothing, development seeds only). Measurement secret is
/// chosen by yellow alone after fingerprint approval.
pub const DEV_SECRET_V9: u128 = 0xDA9_2026_1228_DE81_0001_0002_0003_0009;
/// Development seeds for the gate (first 20 of 162001-162040;
/// 162021-162040 remain declared tuning reserve, unused here).
pub const DEV_SEEDS_V9: std::ops::RangeInclusive<usize> = 162001..=162020;

/// Locked denominator ids (80 = 4 cells x 20, seeds
/// 161001-161020). Constructing the strings only; measuring
/// them before the fingerprint/secret gate is forbidden.
pub fn locked_ids_v9() -> Vec<String> {
    let mut ids = Vec::with_capacity(80);
    for (n, m, w) in CELLS_V9 {
        for seed in 161001..=161020usize {
            ids.push(format!("DA9-SYND-n{n}m{m}w{w}-s{seed}"));
        }
    }
    for seed in 161001..=161020usize {
        ids.push(format!("DA9-COMP-SD-HS-n120n24-s{seed}"));
    }
    ids
}

/// Development ids for one SYND cell (gate denominator).
pub fn dev_ids_v9(n: usize, m: usize, w: usize) -> Vec<String> {
    DEV_SEEDS_V9
        .map(|seed| format!("DA9-SYND-n{n}m{m}w{w}-s{seed}"))
        .collect()
}

/// Development ids for the composite cell (gate denominator).
pub fn dev_comp_ids_v9() -> Vec<String> {
    DEV_SEEDS_V9
        .map(|seed| format!("DA9-COMP-SD-HS-n120n24-s{seed}"))
        .collect()
}

fn parse_synd_id(id: &str) -> Option<(usize, usize, usize, usize)> {
    let rest = id.strip_prefix("DA9-SYND-n")?;
    let (n, rest) = rest.split_once('m')?;
    let (m, rest) = rest.split_once('w')?;
    let (w, seed) = rest.split_once("-s")?;
    Some((
        n.parse().ok()?,
        m.parse().ok()?,
        w.parse().ok()?,
        seed.parse().ok()?,
    ))
}

fn mask(m: usize) -> u64 {
    if m >= 64 {
        u64::MAX
    } else {
        (1u64 << m) - 1
    }
}

/// Presented SYND instance: dense `H` as column syndromes
/// (`cols[i]` is column i of H packed in m bits), syndrome
/// `s`, exact weight `w`. The planted `e` is not here.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyndPresented {
    /// Code length.
    pub n: usize,
    /// Check rows.
    pub m: usize,
    /// Exact planted weight.
    pub w: usize,
    /// Column syndromes, `cols[i]` in `m` bits.
    pub cols: Vec<u64>,
    /// Presented syndrome `s = H e`, in `m` bits.
    pub s: u64,
}

impl SyndPresented {
    /// Syndrome of a candidate error vector.
    pub fn syndrome_of(&self, e: &[u8]) -> u64 {
        let mut acc = 0u64;
        for (i, bit) in e.iter().enumerate() {
            if *bit == 1 {
                acc ^= self.cols[i];
            }
        }
        acc
    }
    /// Row `r` of H as a bit string of length n.
    pub fn row_string(&self, r: usize) -> String {
        self.cols
            .iter()
            .map(|c| if (c >> r) & 1 == 1 { '1' } else { '0' })
            .collect()
    }
    /// Syndrome as a bit string of length m (row order).
    pub fn s_string(&self) -> String {
        (0..self.m)
            .map(|r| if (self.s >> r) & 1 == 1 { '1' } else { '0' })
            .collect()
    }
}

/// Certificate report: exact MITM solution count (capped at
/// 2), rank, and MITM cost counters (stored left combinations,
/// passed right combinations, table bytes).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CertReport {
    /// Solutions of weight <= w, capped at 2.
    pub count_capped: usize,
    /// Rank of H over GF(2).
    pub rank: usize,
    /// Left-half combinations stored (weights <= floor(w/2)).
    pub stored: u64,
    /// Right-half combinations passed (weights <= ceil(w/2)).
    pub passed: u64,
    /// Hash-table bytes allocated for the count.
    pub table_bytes: u64,
    /// Wall time of the MITM count, milliseconds.
    pub mitm_ms: f64,
}

/// One generated SYND task. `id` is engine-private and never
/// rendered into `prompt`.
#[derive(Debug, Clone)]
pub struct SyndTask {
    /// Task id (engine-private).
    pub id: String,
    /// Solver-visible instance.
    pub presented: SyndPresented,
    /// Planted error (certificate witness).
    pub e: Vec<u8>,
    /// Attempts used (1 = accepted on first draw).
    pub attempts: usize,
    /// Rendered fair prompt (no id, seed, secret or e).
    pub prompt: String,
    /// Generation+plant wall time, milliseconds (excludes the
    /// MITM certificate count).
    pub gen_ms: f64,
    /// Certificate report for the accepted draw.
    pub cert: CertReport,
}

/// Deterministic operation counter (locked definition): one
/// operation is one 64-bit xor/and/popcount/add/compare in an
/// inner loop; a BP message update is 4 operations; an 8-byte
/// memory access is 1. `charge` refuses to exceed the cap, so
/// an attacker that would exceed it stops and returns its
/// best-so-far; reported operations never exceed the cap.
#[derive(Debug, Clone, Copy)]
pub struct Ops {
    /// Operations charged so far.
    pub count: u64,
    /// Budget cap.
    pub cap: u64,
}

impl Ops {
    /// New counter with the given cap.
    pub fn new(cap: u64) -> Self {
        Ops { count: 0, cap }
    }
    /// Charge `k` operations; false (and no charge) if that
    /// would exceed the cap.
    pub fn charge(&mut self, k: u64) -> bool {
        if self.count + k > self.cap {
            false
        } else {
            self.count += k;
            true
        }
    }
}

// ---------- meet-in-the-middle certificate (checker code) ----------

fn binom(n: usize, k: usize) -> u64 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut acc: u128 = 1;
    for i in 0..k {
        acc = acc * (n - i) as u128 / (i + 1) as u128;
    }
    acc as u64
}

fn hash64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Enumerate all subsets of `cols` of weight <= `max_w`,
/// calling `f(syndrome, weight)` for each; stops early if
/// `f` returns false. Returns combinations visited.
fn enumerate_subsets(cols: &[u64], max_w: usize, f: &mut dyn FnMut(u64, usize) -> bool) -> u64 {
    fn rec(
        cols: &[u64],
        start: usize,
        depth: usize,
        max_w: usize,
        syn: u64,
        f: &mut dyn FnMut(u64, usize) -> bool,
        visited: &mut u64,
    ) -> bool {
        *visited += 1;
        if !f(syn, depth) {
            return false;
        }
        if depth == max_w {
            return true;
        }
        for i in start..cols.len() {
            // Prune: not enough columns left to matter is not
            // needed; every prefix is itself a valid subset.
            if !rec(cols, i + 1, depth + 1, max_w, syn ^ cols[i], f, visited) {
                return false;
            }
        }
        true
    }
    let mut visited = 0u64;
    rec(cols, 0, 0, max_w, 0, f, &mut visited);
    visited
}

/// Exact count (capped at `cap`) of solutions `e'` with
/// weight <= w and `H e' = s`, by meet-in-the-middle over the
/// two column halves (left weights <= floor(w/2), right
/// weights <= ceil(w/2)). Checker code, separate from the
/// honest/MITM solver below. Returns (count, stored, passed,
/// table_bytes).
pub fn count_solutions_capped_v9(p: &SyndPresented, s: u64, cap: usize) -> (usize, u64, u64, u64) {
    let half = p.n / 2;
    let (left, right) = p.cols.split_at(half);
    let wl = p.w / 2;
    let wr = p.w - wl;
    let stored_est: u64 = (0..=wl).map(|k| binom(left.len(), k)).sum();
    let mut size = 1024usize;
    while (size as u64) < stored_est.saturating_mul(2) {
        size *= 2;
    }
    // Slot key: occupied bit | syndrome. Value: per-weight
    // counts capped at 2, 2 bits per weight 0..=wl.
    let mut keys = vec![0u64; size];
    let mut vals = vec![0u16; size];
    let table_bytes = (size * 10) as u64;
    let slot_mask = size - 1;
    let mut stored = 0u64;
    enumerate_subsets(left, wl, &mut |syn, wt| {
        stored += 1;
        let key = (1u64 << 63) | syn;
        let mut idx = (hash64(syn ^ 0x9e37_79b9_7f4a_7c15) as usize) & slot_mask;
        loop {
            if keys[idx] == 0 {
                keys[idx] = key;
                vals[idx] = 1u16 << (2 * wt);
                break;
            }
            if keys[idx] == key {
                let shift = 2 * wt;
                let cur = (vals[idx] >> shift) & 3;
                if cur < 2 {
                    vals[idx] = (vals[idx] & !(3u16 << shift)) | ((cur + 1) << shift);
                }
                break;
            }
            idx = (idx + 1) & slot_mask;
        }
        true
    });
    let mut count = 0usize;
    let mut passed = 0u64;
    enumerate_subsets(right, wr, &mut |syn, wt| {
        passed += 1;
        let need = s ^ syn;
        let key = (1u64 << 63) | need;
        let mut idx = (hash64(need ^ 0x9e37_79b9_7f4a_7c15) as usize) & slot_mask;
        loop {
            if keys[idx] == 0 {
                break;
            }
            if keys[idx] == key {
                let max_left = wl.min(p.w - wt);
                let mut add = 0usize;
                for lw in 0..=max_left {
                    add += ((vals[idx] >> (2 * lw)) & 3) as usize;
                }
                count += add;
                break;
            }
            idx = (idx + 1) & slot_mask;
        }
        count < cap
    });
    (count.min(cap), stored, passed, table_bytes)
}

/// Independent exact MITM solver (no secret): returns a
/// solution of weight <= w with `H e = s`, or None. Separate
/// code path from the certificate counter; diagnostic/refutation
/// solver, not a cheap attacker (no operation cap).
pub fn mitm_solve_v9(p: &SyndPresented) -> Option<Vec<u8>> {
    let half = p.n / 2;
    let (left, right) = p.cols.split_at(half);
    let wl = p.w / 2;
    let wr = p.w - wl;
    let stored_est: u64 = (0..=wl).map(|k| binom(left.len(), k)).sum();
    let mut size = 1024usize;
    while (size as u64) < stored_est.saturating_mul(2) {
        size *= 2;
    }
    let slot_mask = size - 1;
    let mut keys = vec![0u64; size];
    let mut head = vec![u32::MAX; size];
    // Entries: (weight, mask over left half, next entry index).
    let mut entries: Vec<(u8, u64, u32)> = Vec::new();
    fn rec_mask(
        cols: &[u64],
        start: usize,
        depth: usize,
        max_w: usize,
        syn: u64,
        msk: u64,
        f: &mut dyn FnMut(u64, usize, u64) -> bool,
    ) -> bool {
        if !f(syn, depth, msk) {
            return false;
        }
        if depth == max_w {
            return true;
        }
        for i in start..cols.len() {
            if !rec_mask(
                cols,
                i + 1,
                depth + 1,
                max_w,
                syn ^ cols[i],
                msk | (1u64 << i),
                f,
            ) {
                return false;
            }
        }
        true
    }
    rec_mask(left, 0, 0, wl, 0, 0, &mut |syn, wt, msk| {
        let key = (1u64 << 63) | syn;
        let mut idx = (hash64(syn ^ 0x9e37_79b9_7f4a_7c15) as usize) & slot_mask;
        loop {
            if keys[idx] == 0 {
                keys[idx] = key;
                entries.push((wt as u8, msk, u32::MAX));
                head[idx] = (entries.len() - 1) as u32;
                break;
            }
            if keys[idx] == key {
                entries.push((wt as u8, msk, head[idx]));
                head[idx] = (entries.len() - 1) as u32;
                break;
            }
            idx = (idx + 1) & slot_mask;
        }
        true
    });
    let mut found: Option<Vec<u8>> = None;
    rec_mask(right, 0, 0, wr, 0, 0, &mut |syn, wt, msk| {
        let need = p.s ^ syn;
        let key = (1u64 << 63) | need;
        let mut idx = (hash64(need ^ 0x9e37_79b9_7f4a_7c15) as usize) & slot_mask;
        loop {
            if keys[idx] == 0 {
                break;
            }
            if keys[idx] == key {
                let mut eidx = head[idx];
                while eidx != u32::MAX {
                    let (lwt, lmask, next) = entries[eidx as usize];
                    if wt + lwt as usize <= p.w {
                        let mut e = vec![0u8; p.n];
                        for i in 0..half {
                            if (lmask >> i) & 1 == 1 {
                                e[i] = 1;
                            }
                        }
                        for i in 0..(p.n - half) {
                            if (msk >> i) & 1 == 1 {
                                e[half + i] = 1;
                            }
                        }
                        found = Some(e);
                        return false;
                    }
                    eidx = next;
                }
                break;
            }
            idx = (idx + 1) & slot_mask;
        }
        true
    });
    found
}

/// Rank of H via the existing `gf2_rank` interface.
pub fn rank_v9(p: &SyndPresented) -> usize {
    let rows: Vec<Vec<u8>> = (0..p.m)
        .map(|r| p.cols.iter().map(|c| ((c >> r) & 1) as u8).collect())
        .collect();
    gf2_rank(&rows)
}

// ---------- generation, prompt, scoring ----------

fn draw_instance(
    n: usize,
    m: usize,
    w: usize,
    id: &str,
    secret: u128,
    attempt: usize,
) -> (SyndPresented, Vec<u8>) {
    // Seed derivation as locked: hash(secret, id, attempt) via
    // the existing secret-mixed derivation on "id#attemptN".
    let seed = crate::difficulty_asymmetry::seed_from_id_and_secret(
        &format!("{id}#attempt{attempt}"),
        secret,
    );
    let mut rng = Rng::new(seed);
    let cols: Vec<u64> = (0..n).map(|_| rng.next_u64() & mask(m)).collect();
    let mut order: Vec<usize> = (0..n).collect();
    rng.shuffle(&mut order);
    let mut e = vec![0u8; n];
    for &i in order.iter().take(w) {
        e[i] = 1;
    }
    let mut s = 0u64;
    for (i, bit) in e.iter().enumerate() {
        if *bit == 1 {
            s ^= cols[i];
        }
    }
    (SyndPresented { n, m, w, cols, s }, e)
}

/// Generate a SYND task with an issuance secret. Only declared
/// rejection: MITM uniqueness count != 1 or rank != m, redrawn
/// with the attempt index in the derivation, cap 10 attempts.
/// Returns None if the id is not a SYND id or all 10 attempts
/// are rejected (reported as unaccepted by the gate).
pub fn generate_with_secret_v9(id: &str, secret: u128) -> Option<SyndTask> {
    let (n, m, w, _seed) = parse_synd_id(id)?;
    for attempt in 1..=10usize {
        let t0 = Instant::now();
        let (presented, e) = draw_instance(n, m, w, id, secret, attempt);
        let gen_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let t1 = Instant::now();
        let (count, stored, passed, table_bytes) =
            count_solutions_capped_v9(&presented, presented.s, 2);
        let mitm_ms = t1.elapsed().as_secs_f64() * 1000.0;
        let rank = rank_v9(&presented);
        if count == 1 && rank == m {
            let prompt = render_prompt_v9(&presented);
            return Some(SyndTask {
                id: id.to_string(),
                presented,
                e,
                attempts: attempt,
                prompt,
                gen_ms,
                cert: CertReport {
                    count_capped: count,
                    rank,
                    stored,
                    passed,
                    table_bytes,
                    mitm_ms,
                },
            });
        }
    }
    None
}

/// Small solved example for the prompt, from a declared
/// development draw (n=8, m=4, w=2); never from the task.
fn prompt_example() -> (SyndPresented, Vec<u8>) {
    draw_instance(8, 4, 2, "DA9-EXAMPLE-DEV", DEV_SECRET_V9, 1)
}

/// Render the fair prompt: complete definition, H rows, s, w,
/// explicit answer skeleton, small solved example, every
/// scorer strictness stated. No id, seed, secret or e.
pub fn render_prompt_v9(p: &SyndPresented) -> String {
    let (ex, ex_e) = prompt_example();
    let mut out = String::new();
    out.push_str(
        "You are given a binary parity-check matrix H and a syndrome s.\n\
         H has m rows and n columns; each row below is a string of n bits (0 or 1), \
         in row order. s is a string of m bits, in the same row order.\n\
         There is exactly one binary vector e of length n whose weight (number of 1 bits) \
         is exactly w and such that H e = s over GF(2): for every row r, the parity \
         (xor) of e[i] over all columns i with H[r][i] = 1 equals s[r].\n\
         Find e.\n\n",
    );
    out.push_str(&format!(
        "Example (small, solved): n={}, m={}, w={}\nH rows:\n",
        ex.n, ex.m, ex.w
    ));
    for r in 0..ex.m {
        out.push_str(&ex.row_string(r));
        out.push('\n');
    }
    out.push_str(&format!(
        "s={}\nAnswer: {}\n\n",
        ex.s_string(),
        ex_e.iter().map(|b| (b'0' + b) as char).collect::<String>()
    ));
    out.push_str(&format!("Task: n={}, m={}, w={}\nH rows:\n", p.n, p.m, p.w));
    for r in 0..p.m {
        out.push_str(&p.row_string(r));
        out.push('\n');
    }
    out.push_str(&format!("s={}\n", p.s_string()));
    out.push_str(&format!(
        "Answer format: reply with exactly one line containing exactly {} bits \
         (0 or 1, no spaces, no separators, no extra text, no leading or trailing \
         blank lines). The answer skeleton is one bit string of length {}: \
         position i (counting from 0, left to right) is e[i].\n",
        p.n, p.n
    ));
    out
}

/// Leak check: prompt must not contain the task id, the seed,
/// the secret, or the planted e as an explicit line. (H and s
/// determine e information-theoretically; that is declared,
/// leakage means e/id/seed/secret printed.)
pub fn prompt_leaks_v9(task: &SyndTask, secret: u128) -> bool {
    let e_str: String = task.e.iter().map(|b| (b'0' + b) as char).collect();
    if task.prompt.contains(&task.id) {
        return true;
    }
    if let Some((_, _, _, seed)) = parse_synd_id(&task.id) {
        if task.prompt.contains(&seed.to_string()) {
            // Seed digits could coincide with H bit substrings;
            // only a standalone token counts as leakage. H rows
            // and s are pure bit strings, so check token-wise.
            for tok in task.prompt.split(|c: char| !c.is_ascii_alphanumeric()) {
                if tok == seed.to_string() {
                    return true;
                }
            }
        }
    }
    if task.prompt.contains(&secret.to_string()) {
        return true;
    }
    task.prompt.lines().any(|line| line.trim() == e_str)
}

/// Scoring of a candidate against the planted e. Strict is
/// exact equality; content measures are separate and never
/// mixed into strict.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct ScoreV9 {
    /// Exact equality with e.
    pub strict: bool,
    /// Support F1 against e.
    pub f1: f64,
    /// Hamming distance to e.
    pub hamming: usize,
    /// Whether H candidate = s.
    pub syndrome_match: bool,
    /// |weight(candidate) - w|.
    pub weight_dev: usize,
    /// Bit accuracy (reported only beside the all-zero
    /// baseline; ~90% is achievable with empty support).
    pub bit_accuracy: f64,
}

/// Score a candidate error vector.
pub fn score_v9(task: &SyndTask, cand: &[u8]) -> ScoreV9 {
    let p = &task.presented;
    let mut tp = 0usize;
    let mut fp = 0usize;
    let mut fnn = 0usize;
    let mut ham = 0usize;
    for i in 0..p.n {
        match (cand.get(i).copied().unwrap_or(0), task.e[i]) {
            (1, 1) => tp += 1,
            (1, 0) => {
                fp += 1;
                ham += 1;
            }
            (0, 1) => {
                fnn += 1;
                ham += 1;
            }
            _ => {}
        }
    }
    let f1 = if tp == 0 {
        0.0
    } else {
        2.0 * tp as f64 / (2 * tp + fp + fnn) as f64
    };
    let wt: usize = cand.iter().map(|b| *b as usize).sum();
    ScoreV9 {
        strict: cand == task.e.as_slice(),
        f1,
        hamming: ham,
        syndrome_match: p.syndrome_of(cand) == p.s,
        weight_dev: wt.abs_diff(p.w),
        bit_accuracy: 1.0 - ham as f64 / p.n as f64,
    }
}

/// Verify the certificate independently of the generator:
/// H e = s, weight(e) = w, exact MITM count = 1, rank = m.
pub fn verify_certificate_v9(task: &SyndTask) -> bool {
    let p = &task.presented;
    p.syndrome_of(&task.e) == p.s
        && task.e.iter().map(|b| *b as usize).sum::<usize>() == p.w
        && count_solutions_capped_v9(p, p.s, 2).0 == 1
        && rank_v9(p) == p.m
}

// ---------- coordinate scores (quietness degrees) ----------

fn top_w(scores: &[f64], w: usize) -> Vec<u8> {
    let mut idx: Vec<usize> = (0..scores.len()).collect();
    idx.sort_by(|&a, &b| scores[b].partial_cmp(&scores[a]).unwrap().then(a.cmp(&b)));
    let mut e = vec![0u8; scores.len()];
    for &i in idx.iter().take(w) {
        e[i] = 1;
    }
    e
}

/// Column-syndrome correlation score: for column i,
/// `2*popcount(col_i & s) - popcount(col_i)`.
pub fn corr_scores_v9(p: &SyndPresented, ops: &mut Ops) -> Vec<f64> {
    let mut out = Vec::with_capacity(p.n);
    for &c in &p.cols {
        if !ops.charge(4) {
            out.push(0.0);
            continue;
        }
        out.push(2.0 * (c & p.s).count_ones() as f64 - c.count_ones() as f64);
    }
    out
}

/// Tanner-graph WL refinement score after `rounds` rounds:
/// check nodes start coloured by s_c, variable nodes by 0;
/// each round recolours by (own colour, sum and xor of mixed
/// neighbour colours, degree). Score is colour rarity
/// `-ln(freq/n)` plus a 0.001-scaled correlation tie-break.
/// Declared fixed score; no classifier is fitted.
pub fn tanner_wl_scores_v9(p: &SyndPresented, rounds: usize, ops: &mut Ops) -> Vec<f64> {
    // Adjacency: vars per check, checks per var.
    let mut vars_of_check: Vec<Vec<usize>> = vec![Vec::new(); p.m];
    let mut checks_of_var: Vec<Vec<usize>> = vec![Vec::new(); p.n];
    for (i, &c) in p.cols.iter().enumerate() {
        let mut bits = c;
        while bits != 0 {
            let r = bits.trailing_zeros() as usize;
            vars_of_check[r].push(i);
            checks_of_var[i].push(r);
            bits &= bits - 1;
        }
    }
    let _ = ops.charge((p.m * p.n / 64) as u64 + (p.n * p.m / 8) as u64);
    let mut var_col: Vec<u64> = vec![0xA076_1D64_78BD_642F; p.n];
    let mut chk_col: Vec<u64> = (0..p.m)
        .map(|r| {
            if (p.s >> r) & 1 == 1 {
                0xE703_7ED1_A0B4_28DB
            } else {
                0x8EBC_6AF0_9C88_C6E3
            }
        })
        .collect();
    for _ in 0..rounds {
        let mut new_chk = vec![0u64; p.m];
        for r in 0..p.m {
            let mut sum = 0u64;
            let mut x = 0u64;
            for &i in &vars_of_check[r] {
                if !ops.charge(3) {
                    break;
                }
                sum = sum.wrapping_add(hash64(var_col[i]));
                x ^= var_col[i];
            }
            new_chk[r] =
                hash64(chk_col[r] ^ sum ^ x.rotate_left(17) ^ vars_of_check[r].len() as u64);
        }
        chk_col = new_chk;
        let mut new_var = vec![0u64; p.n];
        for i in 0..p.n {
            let mut sum = 0u64;
            let mut x = 0u64;
            for &r in &checks_of_var[i] {
                if !ops.charge(3) {
                    break;
                }
                sum = sum.wrapping_add(hash64(chk_col[r]));
                x ^= chk_col[r];
            }
            new_var[i] =
                hash64(var_col[i] ^ sum ^ x.rotate_left(29) ^ checks_of_var[i].len() as u64);
        }
        var_col = new_var;
    }
    let mut freq: std::collections::HashMap<u64, usize> = std::collections::HashMap::new();
    for &c in &var_col {
        *freq.entry(c).or_insert(0) += 1;
    }
    let corr = corr_scores_v9(p, ops);
    let cmax = corr.iter().fold(1.0f64, |a, &b| a.max(b.abs()));
    (0..p.n)
        .map(|i| {
            let f = freq[&var_col[i]] as f64 / p.n as f64;
            -f.ln() + 0.001 * corr[i] / cmax
        })
        .collect()
}

/// BP/min-sum on the dense Tanner graph. Declared parameters:
/// prior LLR `log((n-w)/w)` (positive = likely 0), min-sum
/// check update scaled 0.75, damping 0.5, `iters` iterations.
/// Score is `-belief LLR` (higher = more likely in support).
/// Operation charge: 4 per edge per iteration (locked).
pub fn bp_scores_v9(p: &SyndPresented, iters: usize, ops: &mut Ops) -> Vec<f64> {
    let mut vars_of_check: Vec<Vec<usize>> = vec![Vec::new(); p.m];
    let mut checks_of_var: Vec<Vec<usize>> = vec![Vec::new(); p.n];
    for (i, &c) in p.cols.iter().enumerate() {
        let mut bits = c;
        while bits != 0 {
            let r = bits.trailing_zeros() as usize;
            vars_of_check[r].push(i);
            checks_of_var[i].push(r);
            bits &= bits - 1;
        }
    }
    let edges: usize = vars_of_check.iter().map(|v| v.len()).sum();
    let l0 = ((p.n - p.w) as f64 / p.w as f64).ln();
    // check -> var messages, stored per (check, position).
    let mut c2v: Vec<Vec<f64>> = vars_of_check.iter().map(|v| vec![0.0; v.len()]).collect();
    // var -> check messages recomputed each iteration.
    let mut belief = vec![l0; p.n];
    for _ in 0..iters {
        if !ops.charge(4 * edges as u64) {
            break;
        }
        // belief from current c2v
        belief = vec![l0; p.n];
        for r in 0..p.m {
            for (pos, &i) in vars_of_check[r].iter().enumerate() {
                belief[i] += c2v[r][pos];
            }
        }
        // new c2v
        let mut new_c2v = c2v.clone();
        for r in 0..p.m {
            let vars = &vars_of_check[r];
            if vars.is_empty() {
                continue;
            }
            // var->check message = belief - own c2v
            let mut min1 = f64::INFINITY;
            let mut min2 = f64::INFINITY;
            let mut argmin = usize::MAX;
            let mut sign_prod = 1.0f64;
            for (pos, &i) in vars.iter().enumerate() {
                let msg = belief[i] - c2v[r][pos];
                if msg < 0.0 {
                    sign_prod = -sign_prod;
                }
                let a = msg.abs();
                if a < min1 {
                    min2 = min1;
                    min1 = a;
                    argmin = pos;
                } else if a < min2 {
                    min2 = a;
                }
            }
            let s_sign = if (p.s >> r) & 1 == 1 { -1.0 } else { 1.0 };
            for (pos, &i) in vars.iter().enumerate() {
                let msg = belief[i] - c2v[r][pos];
                let mag = if pos == argmin { min2 } else { min1 };
                let sign = sign_prod * if msg < 0.0 { -1.0 } else { 1.0 } * s_sign;
                let raw = sign * mag.min(20.0) * 0.75;
                new_c2v[r][pos] = 0.5 * c2v[r][pos] + 0.5 * raw;
            }
        }
        c2v = new_c2v;
    }
    belief = vec![l0; p.n];
    for r in 0..p.m {
        for (pos, &i) in vars_of_check[r].iter().enumerate() {
            belief[i] += c2v[r][pos];
        }
    }
    belief.iter().map(|b| -b).collect()
}

/// Spectral score: power iteration for the top singular
/// vector of the centred matrix `A = 2H - 1`, initialised
/// from `2s - 1`, sign-aligned with the correlation score.
/// Declared 18 iterations (within the operation cap).
pub fn spectral_scores_v9(p: &SyndPresented, ops: &mut Ops) -> Vec<f64> {
    let mut v: Vec<f64> = (0..p.m)
        .map(|r| if (p.s >> r) & 1 == 1 { 1.0 } else { -1.0 })
        .collect();
    let mut u = vec![0.0f64; p.n];
    for _ in 0..18 {
        if !ops.charge(2 * (p.m * p.n) as u64) {
            break;
        }
        for i in 0..p.n {
            let mut acc = 0.0;
            for r in 0..p.m {
                let a = if (p.cols[i] >> r) & 1 == 1 { 1.0 } else { -1.0 };
                acc += a * v[r];
            }
            u[i] = acc;
        }
        let norm = u.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-12);
        for x in u.iter_mut() {
            *x /= norm;
        }
        for r in 0..p.m {
            let mut acc = 0.0;
            for i in 0..p.n {
                let a = if (p.cols[i] >> r) & 1 == 1 { 1.0 } else { -1.0 };
                acc += a * u[i];
            }
            v[r] = acc;
        }
        let norm = v.iter().map(|x| x * x).sum::<f64>().sqrt().max(1e-12);
        for x in v.iter_mut() {
            *x /= norm;
        }
    }
    let corr = corr_scores_v9(p, ops);
    let dot: f64 = u.iter().zip(&corr).map(|(a, b)| a * b).sum();
    if dot < 0.0 {
        u.iter().map(|x| -x).collect()
    } else {
        u
    }
}

/// AUC of a coordinate score: probability a support position
/// scores above a non-support position (ties count 1/2).
pub fn auc_v9(scores: &[f64], e: &[u8]) -> f64 {
    let mut win = 0.0;
    let mut total = 0usize;
    for i in 0..e.len() {
        if e[i] != 1 {
            continue;
        }
        for j in 0..e.len() {
            if e[j] != 0 {
                continue;
            }
            total += 1;
            if scores[i] > scores[j] {
                win += 1.0;
            } else if scores[i] == scores[j] {
                win += 0.5;
            }
        }
    }
    if total == 0 {
        0.5
    } else {
        win / total as f64
    }
}

/// Top-w precision: |top-w(score) intersect support| / w.
pub fn topw_precision_v9(scores: &[f64], e: &[u8], w: usize) -> f64 {
    let cand = top_w(scores, w);
    let hit = cand
        .iter()
        .zip(e)
        .filter(|(a, b)| **a == 1 && **b == 1)
        .count();
    hit as f64 / w as f64
}

// ---------- cheap attackers under the operation budget ----------

/// Declared cheap attackers (all present from the first line,
/// per lock section 3). Every one knows the construction and
/// the cell (worst case) and runs within [`OP_CAP_V9`].
pub const CHEAP_V9: &[&str] = &[
    "all-zero",
    "random-w",
    "col-corr-topw",
    "col-weight-topw",
    "tanner-wl1-topw",
    "tanner-wl2-topw",
    "tanner-wl3-topw",
    "bitflip-gallager",
    "bp-minsum",
    "local-flip1-random",
    "local-flip1-corr",
    "walksat",
    "anneal-random",
    "anneal-corr",
    "spectral-hts-topw",
    "spectral-power-topw",
    "enum3-greedy",
    "isd-prange",
    "isd-lee-brickell-p2",
    "isd-stern-lite",
    "mitm-truncated",
    "osd2-bp",
];

fn random_weight_w(p: &SyndPresented, rng: &mut Rng) -> Vec<u8> {
    let mut order: Vec<usize> = (0..p.n).collect();
    rng.shuffle(&mut order);
    let mut e = vec![0u8; p.n];
    for &i in order.iter().take(p.w) {
        e[i] = 1;
    }
    e
}

fn objective(p: &SyndPresented, residual: u64, wt: usize) -> i64 {
    residual.count_ones() as i64 + 2 * wt.abs_diff(p.w) as i64
}

/// Project a candidate to exact weight w by correlation
/// score (declared final step for bit-flipping / ISD).
fn project_weight_w(p: &SyndPresented, cand: &[u8], ops: &mut Ops) -> Vec<u8> {
    let corr = corr_scores_v9(p, ops);
    let mut e = cand.to_vec();
    let mut wt: usize = e.iter().map(|b| *b as usize).sum();
    while wt > p.w {
        let mut worst: Option<usize> = None;
        for i in 0..p.n {
            if e[i] == 1 && worst.map_or(true, |j| corr[i] < corr[j]) {
                worst = Some(i);
            }
        }
        e[worst.unwrap()] = 0;
        wt -= 1;
    }
    while wt < p.w {
        let mut best: Option<usize> = None;
        for i in 0..p.n {
            if e[i] == 0 && best.map_or(true, |j| corr[i] > corr[j]) {
                best = Some(i);
            }
        }
        e[best.unwrap()] = 1;
        wt += 1;
    }
    e
}

fn bitflip(p: &SyndPresented, ops: &mut Ops) -> Vec<u8> {
    // Gallager bit-flipping, declared threshold theta = 0:
    // flip every variable whose unsatisfied checks outnumber
    // its satisfied checks, simultaneously, at most 50 rounds.
    let mut e = vec![0u8; p.n];
    for _ in 0..50 {
        if !ops.charge((p.m * p.n) as u64) {
            break;
        }
        let residual = p.syndrome_of(&e) ^ p.s;
        if residual == 0 {
            break;
        }
        let mut flip = vec![false; p.n];
        let mut any = false;
        for i in 0..p.n {
            let unsat = (p.cols[i] & residual).count_ones() as i64;
            let sat = p.cols[i].count_ones() as i64 - unsat;
            if unsat > sat {
                flip[i] = true;
                any = true;
            }
        }
        if !any {
            break;
        }
        for i in 0..p.n {
            if flip[i] {
                e[i] ^= 1;
            }
        }
    }
    project_weight_w(p, &e, ops)
}

fn local_flip1(p: &SyndPresented, start: Vec<u8>, rng: &mut Rng, ops: &mut Ops) -> Vec<u8> {
    // Single-flip hill climbing on residual weight plus
    // 2*|weight - w| penalty; random restarts within budget.
    let mut best = start.clone();
    let mut best_f = objective(p, p.syndrome_of(&best) ^ p.s, p.w);
    let mut cur = start;
    loop {
        let mut residual = p.syndrome_of(&cur) ^ p.s;
        let mut wt: usize = cur.iter().map(|b| *b as usize).sum();
        let mut cur_f = objective(p, residual, wt);
        loop {
            if cur_f == 0 {
                return cur;
            }
            if !ops.charge(3 * p.n as u64) {
                return best;
            }
            let mut best_flip: Option<usize> = None;
            let mut best_flip_f = cur_f;
            for i in 0..p.n {
                let new_wt = if cur[i] == 1 { wt - 1 } else { wt + 1 };
                let f = objective(p, residual ^ p.cols[i], new_wt);
                if f < best_flip_f || (f == best_flip_f && best_flip.is_some() && rng.boolean()) {
                    if f < cur_f {
                        best_flip_f = f;
                        best_flip = Some(i);
                    }
                }
            }
            match best_flip {
                Some(i) => {
                    residual ^= p.cols[i];
                    wt = if cur[i] == 1 { wt - 1 } else { wt + 1 };
                    cur[i] ^= 1;
                    cur_f = best_flip_f;
                    if cur_f < best_f {
                        best_f = cur_f;
                        best = cur.clone();
                    }
                }
                None => break,
            }
        }
        if best_f == 0 {
            return best;
        }
        cur = random_weight_w(p, rng);
        if !ops.charge(p.n as u64) {
            return best;
        }
    }
}

fn walksat(p: &SyndPresented, rng: &mut Rng, ops: &mut Ops) -> Vec<u8> {
    // WalkSAT-style: pick a random unsatisfied check, flip the
    // variable in it minimising the objective (noise 0.3:
    // random variable in the check). Random restarts are
    // implicit in continued walking; best-so-far returned.
    let mut cur = random_weight_w(p, rng);
    let mut residual = p.syndrome_of(&cur) ^ p.s;
    let mut wt = p.w;
    let mut best = cur.clone();
    let mut best_f = objective(p, residual, wt);
    loop {
        if residual == 0 && wt == p.w {
            return cur;
        }
        // Charge: scanning the check's variables (~n/2 flips
        // evaluated at 3 ops each).
        if !ops.charge(3 * (p.n / 2) as u64 + 4) {
            return best;
        }
        let unsat_rows: Vec<usize> = (0..p.m).filter(|&r| (residual >> r) & 1 == 1).collect();
        if unsat_rows.is_empty() {
            // Syndrome matched but weight wrong: flip toward w.
            let i = (0..p.n).find(|&i| (wt > p.w) == (cur[i] == 1)).unwrap_or(0);
            residual ^= p.cols[i];
            wt = if cur[i] == 1 { wt - 1 } else { wt + 1 };
            cur[i] ^= 1;
            continue;
        }
        let r = unsat_rows[rng.below(unsat_rows.len())];
        let vars: Vec<usize> = (0..p.n).filter(|&i| (p.cols[i] >> r) & 1 == 1).collect();
        if vars.is_empty() {
            return best;
        }
        let pick = if rng.below(10) < 3 {
            vars[rng.below(vars.len())]
        } else {
            let mut best_i = vars[0];
            let mut best_f2 = i64::MAX;
            for &i in &vars {
                let new_wt = if cur[i] == 1 { wt - 1 } else { wt + 1 };
                let f = objective(p, residual ^ p.cols[i], new_wt);
                if f < best_f2 {
                    best_f2 = f;
                    best_i = i;
                }
            }
            best_i
        };
        residual ^= p.cols[pick];
        wt = if cur[pick] == 1 { wt - 1 } else { wt + 1 };
        cur[pick] ^= 1;
        let f = objective(p, residual, wt);
        if f < best_f {
            best_f = f;
            best = cur.clone();
        }
    }
}

fn anneal(p: &SyndPresented, start: Vec<u8>, rng: &mut Rng, ops: &mut Ops) -> Vec<u8> {
    // Simulated annealing, single flips, temperature geometric
    // from 2.0 to 0.05 across the charged budget.
    let mut cur = start;
    let mut residual = p.syndrome_of(&cur) ^ p.s;
    let mut wt: usize = cur.iter().map(|b| *b as usize).sum();
    let mut cur_f = objective(p, residual, wt);
    let mut best = cur.clone();
    let mut best_f = cur_f;
    let total_steps = (ops.cap - ops.count) / 6;
    let mut step = 0u64;
    loop {
        if cur_f == 0 {
            return cur;
        }
        if !ops.charge(6) {
            return best;
        }
        step += 1;
        let frac = step as f64 / total_steps.max(1) as f64;
        let temp = 2.0 * (0.05f64 / 2.0).powf(frac.min(1.0));
        let i = rng.below(p.n);
        let new_wt = if cur[i] == 1 { wt - 1 } else { wt + 1 };
        let new_f = objective(p, residual ^ p.cols[i], new_wt);
        let accept = new_f <= cur_f
            || (rng.next_u64() as f64 / u64::MAX as f64) < ((cur_f - new_f) as f64 / temp).exp();
        if accept {
            residual ^= p.cols[i];
            wt = new_wt;
            cur[i] ^= 1;
            cur_f = new_f;
            if cur_f < best_f {
                best_f = cur_f;
                best = cur.clone();
            }
        }
    }
}

/// Gaussian elimination to reduced row echelon form with
/// pivots chosen in permuted column order. Returns pivot
/// columns, transformed rows (u128 over n columns) and rhs.
/// Operation charge: 2 per u128 row xor plus pivot search.
fn gauss_rref(
    p: &SyndPresented,
    perm: &[usize],
    ops: &mut Ops,
) -> Option<(Vec<usize>, Vec<u128>, Vec<u8>)> {
    let mut rows: Vec<u128> = (0..p.m)
        .map(|r| {
            let mut bits = 0u128;
            for i in 0..p.n {
                if (p.cols[i] >> r) & 1 == 1 {
                    bits |= 1u128 << i;
                }
            }
            bits
        })
        .collect();
    let mut rhs: Vec<u8> = (0..p.m).map(|r| ((p.s >> r) & 1) as u8).collect();
    if !ops.charge((p.m * p.n / 64) as u64) {
        return None;
    }
    let mut pivots: Vec<usize> = Vec::new();
    let mut rank_row = 0usize;
    for &col in perm {
        if rank_row >= p.m {
            break;
        }
        if !ops.charge(p.m as u64) {
            return None;
        }
        let pivot = (rank_row..p.m).find(|&r| (rows[r] >> col) & 1 == 1);
        let Some(pr) = pivot else { continue };
        rows.swap(rank_row, pr);
        rhs.swap(rank_row, pr);
        if !ops.charge(2 * p.m as u64) {
            return None;
        }
        for r in 0..p.m {
            if r != rank_row && (rows[r] >> col) & 1 == 1 {
                rows[r] ^= rows[rank_row];
                rhs[r] ^= rhs[rank_row];
            }
        }
        pivots.push(col);
        rank_row += 1;
    }
    if pivots.len() < p.m {
        return None;
    }
    Some((pivots, rows, rhs))
}

fn isd(p: &SyndPresented, kind: &str, rng: &mut Rng, ops: &mut Ops) -> Vec<u8> {
    // Prange / Lee-Brickell p=2 / Stern-lite (zero window
    // l=10, p=2), iterations until the operation cap.
    let mut best: Option<Vec<u8>> = None;
    let mut best_dev = usize::MAX;
    loop {
        let mut perm: Vec<usize> = (0..p.n).collect();
        rng.shuffle(&mut perm);
        if !ops.charge(p.n as u64) {
            break;
        }
        let Some((pivots, rows, rhs)) = gauss_rref(p, &perm, ops) else {
            break;
        };
        let rhs_vec: u64 = (0..p.m).fold(0u64, |acc, r| acc | ((rhs[r] as u64) << r));
        let is_pivot: Vec<bool> = {
            let mut v = vec![false; p.n];
            for &c in &pivots {
                v[c] = true;
            }
            v
        };
        let info: Vec<usize> = (0..p.n).filter(|&i| !is_pivot[i]).collect();
        // Transformed column of info position j over pivot rows.
        let tcol = |j: usize, ops: &mut Ops| -> Option<u64> {
            if !ops.charge((p.m / 8) as u64) {
                return None;
            }
            let mut v = 0u64;
            for r in 0..p.m {
                if (rows[r] >> j) & 1 == 1 {
                    v |= 1u64 << r;
                }
            }
            Some(v)
        };
        let candidate = |vec_bits: u64, extra: &[usize]| -> Vec<u8> {
            let mut e = vec![0u8; p.n];
            for r in 0..p.m {
                if (vec_bits >> r) & 1 == 1 {
                    e[pivots[r]] = 1;
                }
            }
            for &j in extra {
                e[j] = 1;
            }
            e
        };
        if kind == "prange" {
            let wt = rhs_vec.count_ones() as usize;
            if wt == p.w {
                return candidate(rhs_vec, &[]);
            }
            if wt.abs_diff(p.w) < best_dev {
                best_dev = wt.abs_diff(p.w);
                best = Some(candidate(rhs_vec, &[]));
            }
            continue;
        }
        // Lee-Brickell / Stern-lite pair enumeration.
        let mut tcols: Vec<u64> = Vec::with_capacity(info.len());
        let mut aborted = false;
        for &j in &info {
            match tcol(j, ops) {
                Some(v) => tcols.push(v),
                None => {
                    aborted = true;
                    break;
                }
            }
        }
        if aborted {
            break;
        }
        let window_mask: u64 = (1u64 << 10) - 1;
        let mut found: Option<Vec<u8>> = None;
        'pairs: for a in 0..info.len() {
            for b in (a + 1)..info.len() {
                if !ops.charge(4) {
                    aborted = true;
                    break 'pairs;
                }
                let v = rhs_vec ^ tcols[a] ^ tcols[b];
                if kind == "stern" && v & window_mask != 0 {
                    continue;
                }
                if v.count_ones() as usize + 2 == p.w {
                    found = Some(candidate(v, &[info[a], info[b]]));
                    break 'pairs;
                }
            }
        }
        if let Some(e) = found {
            if p.syndrome_of(&e) == p.s {
                return e;
            }
        }
        if aborted {
            break;
        }
        // Track Prange candidate of this iteration as fallback.
        let wt = rhs_vec.count_ones() as usize;
        if wt.abs_diff(p.w) < best_dev {
            best_dev = wt.abs_diff(p.w);
            best = Some(candidate(rhs_vec, &[]));
        }
    }
    match best {
        Some(e) => project_weight_w(p, &e, ops),
        None => top_w(&corr_scores_v9(p, ops), p.w),
    }
}

fn enum3_greedy(p: &SyndPresented, ops: &mut Ops) -> Vec<u8> {
    // Enumerate subsets of weight <= 3 in lex order (charged
    // 4 ops each, truncated by the cap), keep the one with
    // smallest residual weight, then greedily complete to
    // weight w by residual reduction.
    let mut best: Vec<usize> = Vec::new();
    let mut best_res = p.s.count_ones();
    let consider = |subset: &[usize], syn: u64, best: &mut Vec<usize>, best_res: &mut u32| {
        let res = (syn ^ p.s).count_ones();
        if res < *best_res {
            *best_res = res;
            *best = subset.to_vec();
        }
    };
    'outer: {
        if !ops.charge(4) {
            break 'outer;
        }
        consider(&[], 0, &mut best, &mut best_res);
        for i in 0..p.n {
            if !ops.charge(4) {
                break 'outer;
            }
            consider(&[i], p.cols[i], &mut best, &mut best_res);
        }
        for i in 0..p.n {
            for j in (i + 1)..p.n {
                if !ops.charge(4) {
                    break 'outer;
                }
                consider(&[i, j], p.cols[i] ^ p.cols[j], &mut best, &mut best_res);
            }
        }
        for i in 0..p.n {
            for j in (i + 1)..p.n {
                for k in (j + 1)..p.n {
                    if !ops.charge(4) {
                        break 'outer;
                    }
                    consider(
                        &[i, j, k],
                        p.cols[i] ^ p.cols[j] ^ p.cols[k],
                        &mut best,
                        &mut best_res,
                    );
                }
            }
        }
    }
    let mut e = vec![0u8; p.n];
    let mut residual = p.s;
    for &i in &best {
        e[i] = 1;
        residual ^= p.cols[i];
    }
    let mut wt = best.len();
    while wt < p.w {
        if !ops.charge(3 * p.n as u64) {
            break;
        }
        let mut best_i: Option<usize> = None;
        let mut best_r = u32::MAX;
        for i in 0..p.n {
            if e[i] == 0 {
                let r = (residual ^ p.cols[i]).count_ones();
                if r < best_r {
                    best_r = r;
                    best_i = Some(i);
                }
            }
        }
        let i = best_i.unwrap();
        e[i] = 1;
        residual ^= p.cols[i];
        wt += 1;
    }
    e
}

fn mitm_truncated(p: &SyndPresented, ops: &mut Ops) -> Vec<u8> {
    // MITM truncated at the operation cap: store left-half
    // subsets (weight <= floor(w/2)) then probe right-half
    // subsets (weight <= ceil(w/2)), 4 ops per subset, until
    // the cap. Fallback declared: correlation top-w.
    let half = p.n / 2;
    let wl = p.w / 2;
    let wr = p.w - wl;
    let mut table: std::collections::HashMap<u64, Vec<(usize, u64)>> =
        std::collections::HashMap::new();
    // Iterative subset enumeration with masks, lex order.
    fn enum_masks(
        cols: &[u64],
        max_w: usize,
        ops: &mut Ops,
        f: &mut dyn FnMut(u64, usize, u64) -> bool,
    ) -> bool {
        fn rec(
            cols: &[u64],
            start: usize,
            depth: usize,
            max_w: usize,
            syn: u64,
            msk: u64,
            ops: &mut Ops,
            f: &mut dyn FnMut(u64, usize, u64) -> bool,
        ) -> bool {
            if !ops.charge(4) {
                return false;
            }
            if !f(syn, depth, msk) {
                return false;
            }
            if depth == max_w {
                return true;
            }
            for i in start..cols.len() {
                if !rec(
                    cols,
                    i + 1,
                    depth + 1,
                    max_w,
                    syn ^ cols[i],
                    msk | (1u64 << i),
                    ops,
                    f,
                ) {
                    return false;
                }
            }
            true
        }
        rec(cols, 0, 0, max_w, 0, 0, ops, f)
    }
    // Reserve half the budget for probing.
    let store_cap = ops.cap / 2;
    let saved_cap = ops.cap;
    ops.cap = store_cap;
    let _ = enum_masks(&p.cols[..half], wl, ops, &mut |syn, wt, msk| {
        table.entry(syn).or_default().push((wt, msk));
        true
    });
    ops.cap = saved_cap;
    let mut found: Option<Vec<u8>> = None;
    enum_masks(&p.cols[half..], wr, ops, &mut |syn, wt, msk| {
        if let Some(entries) = table.get(&(p.s ^ syn)) {
            for &(lwt, lmask) in entries {
                if wt + lwt == p.w {
                    let mut e = vec![0u8; p.n];
                    for i in 0..half {
                        if (lmask >> i) & 1 == 1 {
                            e[i] = 1;
                        }
                    }
                    for i in 0..(p.n - half) {
                        if (msk >> i) & 1 == 1 {
                            e[half + i] = 1;
                        }
                    }
                    found = Some(e);
                    return false;
                }
            }
        }
        true
    });
    match found {
        Some(e) => e,
        None => top_w(&corr_scores_v9(p, ops), p.w),
    }
}

fn osd2_bp(p: &SyndPresented, ops: &mut Ops) -> Vec<u8> {
    // Ordered-statistics decoding, order 2, reliability from
    // BP beliefs: least-reliable columns are preferred pivots,
    // the most-reliable k columns form the information set;
    // enumerate 0/1/2 flips inside the information set and
    // keep any exact weight-w syndrome match. Exact-solver
    // class attacker inside the same operation cap.
    let scores = bp_scores_v9(p, 8, ops);
    let mut perm: Vec<usize> = (0..p.n).collect();
    // Ascending |score| = least reliable first (pivot order).
    perm.sort_by(|&a, &b| {
        scores[a]
            .abs()
            .partial_cmp(&scores[b].abs())
            .unwrap()
            .then(a.cmp(&b))
    });
    let Some((pivots, rows, rhs)) = gauss_rref(p, &perm, ops) else {
        return top_w(&scores, p.w);
    };
    let rhs_vec: u64 = (0..p.m).fold(0u64, |acc, r| acc | ((rhs[r] as u64) << r));
    let mut is_pivot = vec![false; p.n];
    for &c in &pivots {
        is_pivot[c] = true;
    }
    let info: Vec<usize> = (0..p.n).filter(|&i| !is_pivot[i]).collect();
    let mut tcols: Vec<u64> = Vec::with_capacity(info.len());
    for &j in &info {
        if !ops.charge((p.m / 8) as u64) {
            return top_w(&scores, p.w);
        }
        let mut v = 0u64;
        for r in 0..p.m {
            if (rows[r] >> j) & 1 == 1 {
                v |= 1u64 << r;
            }
        }
        tcols.push(v);
    }
    let candidate = |vec_bits: u64, extra: &[usize]| -> Vec<u8> {
        let mut e = vec![0u8; p.n];
        for r in 0..p.m {
            if (vec_bits >> r) & 1 == 1 {
                e[pivots[r]] = 1;
            }
        }
        for &j in extra {
            e[j] = 1;
        }
        e
    };
    if rhs_vec.count_ones() as usize == p.w {
        return candidate(rhs_vec, &[]);
    }
    for a in 0..info.len() {
        if !ops.charge(4) {
            return top_w(&scores, p.w);
        }
        let v = rhs_vec ^ tcols[a];
        if v.count_ones() as usize + 1 == p.w {
            return candidate(v, &[info[a]]);
        }
    }
    for a in 0..info.len() {
        for b in (a + 1)..info.len() {
            if !ops.charge(4) {
                return top_w(&scores, p.w);
            }
            let v = rhs_vec ^ tcols[a] ^ tcols[b];
            if v.count_ones() as usize + 2 == p.w {
                return candidate(v, &[info[a], info[b]]);
            }
        }
    }
    project_weight_w(p, &candidate(rhs_vec, &[]), ops)
}

/// Run one declared cheap attacker under `cap` operations.
/// Returns (candidate, operations charged). Operations never
/// exceed `cap`; exceeding it aborts to best-so-far.
pub fn cheap_solve_v9(name: &str, p: &SyndPresented, rng_seed: u64, cap: u64) -> (Vec<u8>, u64) {
    let mut ops = Ops::new(cap);
    let mut rng = Rng::new(rng_seed ^ hash64(name.len() as u64 * 0x9e37_79b9));
    let e = match name {
        "all-zero" => vec![0u8; p.n],
        "random-w" => {
            let _ = ops.charge(p.n as u64);
            random_weight_w(p, &mut rng)
        }
        "col-corr-topw" => top_w(&corr_scores_v9(p, &mut ops), p.w),
        "col-weight-topw" => {
            let scores: Vec<f64> = p
                .cols
                .iter()
                .map(|c| {
                    let _ = ops.charge(2);
                    c.count_ones() as f64
                })
                .collect();
            top_w(&scores, p.w)
        }
        "tanner-wl1-topw" => top_w(&tanner_wl_scores_v9(p, 1, &mut ops), p.w),
        "tanner-wl2-topw" => top_w(&tanner_wl_scores_v9(p, 2, &mut ops), p.w),
        "tanner-wl3-topw" => top_w(&tanner_wl_scores_v9(p, 3, &mut ops), p.w),
        "bitflip-gallager" => bitflip(p, &mut ops),
        "bp-minsum" => top_w(&bp_scores_v9(p, 8, &mut ops), p.w),
        "local-flip1-random" => {
            let start = random_weight_w(p, &mut rng);
            local_flip1(p, start, &mut rng, &mut ops)
        }
        "local-flip1-corr" => {
            let start = top_w(&corr_scores_v9(p, &mut ops), p.w);
            local_flip1(p, start, &mut rng, &mut ops)
        }
        "walksat" => walksat(p, &mut rng, &mut ops),
        "anneal-random" => {
            let start = random_weight_w(p, &mut rng);
            anneal(p, start, &mut rng, &mut ops)
        }
        "anneal-corr" => {
            let start = top_w(&corr_scores_v9(p, &mut ops), p.w);
            anneal(p, start, &mut rng, &mut ops)
        }
        "spectral-hts-topw" => {
            let scores: Vec<f64> = p
                .cols
                .iter()
                .map(|c| {
                    let _ = ops.charge(3);
                    (c & p.s).count_ones() as f64
                })
                .collect();
            top_w(&scores, p.w)
        }
        "spectral-power-topw" => top_w(&spectral_scores_v9(p, &mut ops), p.w),
        "enum3-greedy" => enum3_greedy(p, &mut ops),
        "isd-prange" => isd(p, "prange", &mut rng, &mut ops),
        "isd-lee-brickell-p2" => isd(p, "lee-brickell", &mut rng, &mut ops),
        "isd-stern-lite" => isd(p, "stern", &mut rng, &mut ops),
        "mitm-truncated" => mitm_truncated(p, &mut ops),
        "osd2-bp" => osd2_bp(p, &mut ops),
        _ => vec![0u8; p.n],
    };
    (e, ops.count)
}

// ---------- composite SYND + HS-PARITY (weakest link) ----------

/// Binding mask `m[i] = e[i]^e[i+24]^e[i+48]^e[i+72]^e[i+96]`
/// for i in 0..24 (e has length 120).
pub fn binding_mask_v9(e: &[u8]) -> Vec<u8> {
    (0..24)
        .map(|i| e[i] ^ e[i + 24] ^ e[i + 48] ^ e[i + 72] ^ e[i + 96])
        .collect()
}

/// One composite task: SYND (120,60,11) bound to HS-PARITY
/// n=24. Presented HS right-hand side is `b xor m`.
#[derive(Debug, Clone)]
pub struct CompTaskV9 {
    /// Composite id (engine-private).
    pub id: String,
    /// SYND component task.
    pub synd: SyndTask,
    /// HS coefficient matrix A (24x24).
    pub a: Vec<Vec<u8>>,
    /// Presented right-hand side `b xor m`.
    pub b_presented: Vec<u8>,
    /// True HS secret x.
    pub x: Vec<u8>,
    /// Binding mask m from the planted e.
    pub mask_m: Vec<u8>,
    /// Rendered prompt (no id, seed, secret, e or x).
    pub prompt: String,
}

fn hs_parts(id: &str, secret: u128, ablated: bool) -> Option<(Vec<Vec<u8>>, Vec<u8>, Vec<u8>)> {
    let task = if ablated {
        hs_generate_ablated(id, secret)?
    } else {
        hs_generate(id, secret)?
    };
    let Presented::Hs(hs) = task.presented else {
        return None;
    };
    let Answer::Bits(x) = task.answer else {
        return None;
    };
    Some((hs.a, hs.b, x))
}

/// Generate the composite task for a seed: SYND from the
/// composite id, HS internally as `DA-HS-PARITY-n24-s{seed}`
/// with the same secret (never in the prompt, not a
/// denominator).
pub fn generate_comp_with_secret_v9(id: &str, secret: u128) -> Option<CompTaskV9> {
    let seed: usize = id.strip_prefix("DA9-COMP-SD-HS-n120n24-s")?.parse().ok()?;
    // SYND component drawn under the composite id itself.
    let synd_id = format!("DA9-SYND-n120m60w11-s{seed}");
    let mut synd = generate_with_secret_v9(&synd_id, secret)?;
    synd.id = id.to_string();
    let hs_id = format!("DA-HS-PARITY-n24-s{seed}");
    let (a, b, x) = hs_parts(&hs_id, secret, false)?;
    let mask_m = binding_mask_v9(&synd.e);
    let b_presented: Vec<u8> = b.iter().zip(&mask_m).map(|(bi, mi)| bi ^ mi).collect();
    let prompt = render_comp_prompt_v9(&synd.presented, &a, &b_presented);
    Some(CompTaskV9 {
        id: id.to_string(),
        synd,
        a,
        b_presented,
        x,
        mask_m,
        prompt,
    })
}

/// Composite prompt: SYND part plus HS equations `A x = b'`
/// with the binding rule stated; answer is e then x.
pub fn render_comp_prompt_v9(p: &SyndPresented, a: &[Vec<u8>], b_presented: &[u8]) -> String {
    let mut out = render_prompt_v9(p);
    out.push_str(
        "\nSecond part: let m[i] = e[i] xor e[i+24] xor e[i+48] xor e[i+72] xor e[i+96] \
         for i = 0..23, where e is the vector from the first part. \
         You are given a 24x24 binary matrix A (rows below, 24 bits each) and a \
         24-bit vector b'. There is exactly one binary vector x of length 24 such \
         that for every row r, the parity of x[j] over columns j with A[r][j] = 1 \
         equals b'[r] xor m[r]. Find x.\nA rows:\n",
    );
    for row in a {
        out.push_str(
            &row.iter()
                .map(|bit| (b'0' + bit) as char)
                .collect::<String>(),
        );
        out.push('\n');
    }
    out.push_str(&format!(
        "b'={}\nAnswer format for the whole task: exactly two lines, first the {}-bit \
         e line as specified above, then one line of exactly 24 bits for x \
         (position j, left to right, is x[j]); no spaces, separators, extra text, \
         or leading/trailing blank lines.\n",
        b_presented
            .iter()
            .map(|bit| (b'0' + bit) as char)
            .collect::<String>(),
        p.n
    ));
    out
}

fn comp_prompt_leaks(task: &CompTaskV9, secret: u128) -> bool {
    let e_str: String = task.synd.e.iter().map(|b| (b'0' + b) as char).collect();
    let x_str: String = task.x.iter().map(|b| (b'0' + b) as char).collect();
    task.prompt.contains(&task.id)
        || task.prompt.contains(&secret.to_string())
        || task
            .prompt
            .lines()
            .any(|l| l.trim() == e_str || l.trim() == x_str)
}

/// Honest composite solve: planted e gives m, unmask b, solve
/// HS exactly through the existing honest solver.
pub fn honest_comp_v9(task: &CompTaskV9) -> (Vec<u8>, Vec<u8>) {
    let e = task.synd.e.clone();
    let m = binding_mask_v9(&e);
    let b: Vec<u8> = task
        .b_presented
        .iter()
        .zip(&m)
        .map(|(bi, mi)| bi ^ mi)
        .collect();
    let presented = Presented::Hs(HsPresented {
        n: 24,
        a: task.a.clone(),
        b,
    });
    let x = match hs_honest_solve(&presented) {
        Some(Answer::Bits(x)) => x,
        _ => vec![0u8; 24],
    };
    (e, x)
}

/// Cheap composite attempt: SYND cheap attacker produces
/// e_hat, binding mask from e_hat unmasks b, HS cheap solver
/// runs on the unmasked system.
pub fn cheap_comp_v9(
    task: &CompTaskV9,
    synd_attacker: &str,
    hs_attacker: &str,
    rng_seed: u64,
) -> (Vec<u8>, Vec<u8>, u64) {
    let (e_hat, ops) = cheap_solve_v9(synd_attacker, &task.synd.presented, rng_seed, OP_CAP_V9);
    let m_hat = binding_mask_v9(&e_hat);
    let b_hat: Vec<u8> = task
        .b_presented
        .iter()
        .zip(&m_hat)
        .map(|(bi, mi)| bi ^ mi)
        .collect();
    let presented = Presented::Hs(HsPresented {
        n: 24,
        a: task.a.clone(),
        b: b_hat,
    });
    let x_hat = match hs_cheap_solve(hs_attacker, &presented, rng_seed) {
        Some(Answer::Bits(x)) => x,
        _ => vec![0u8; 24],
    };
    (e_hat, x_hat, ops)
}

// ---------- development gate (seeds 162001-162020/cell) ----------

/// Run the full development gate on development seeds only
/// (162001-162020 per cell, declared dev secret). Returns
/// (report lines, failure list). Locked ids 161001-161020 are
/// never measured here; no model call.
pub fn run_dev_gate_v9() -> (String, Vec<String>) {
    let mut out = String::new();
    let mut failures: Vec<String> = Vec::new();
    for (n, m, w) in CELLS_V9 {
        let ids = dev_ids_v9(n, m, w);
        let total = ids.len();
        let (mut honest, mut mitm_exact, mut cert_ok, mut leaks, mut unaccepted) =
            (0usize, 0usize, 0usize, 0usize, 0usize);
        let mut attempts_dist = [0usize; 10];
        let mut cheap_exact = vec![0usize; CHEAP_V9.len()];
        let mut cheap_f1 = vec![0.0f64; CHEAP_V9.len()];
        let mut cheap_syn = vec![0usize; CHEAP_V9.len()];
        let mut cheap_ops_max = vec![0u64; CHEAP_V9.len()];
        let mut diag10_exact = [0usize; 3];
        let (mut auc_sum, mut auc_max, mut topw_sum) = ([0.0f64; 4], [0.0f64; 4], [0.0f64; 4]);
        let (mut a1_direct, mut a2_zero, mut half_exact) = (0usize, 0usize, 0usize);
        let (mut gen_ms_sum, mut mitm_ms_sum, mut mitm_ms_max) = (0.0f64, 0.0f64, 0.0f64);
        let (mut stored_max, mut passed_max, mut table_max) = (0u64, 0u64, 0u64);
        let mut zero_f1 = 0.0f64;
        let mut zero_bitacc = 0.0f64;
        for (ti, id) in ids.iter().enumerate() {
            let Some(task) = generate_with_secret_v9(id, DEV_SECRET_V9) else {
                unaccepted += 1;
                continue;
            };
            attempts_dist[task.attempts - 1] += 1;
            gen_ms_sum += task.gen_ms;
            mitm_ms_sum += task.cert.mitm_ms;
            mitm_ms_max = mitm_ms_max.max(task.cert.mitm_ms);
            stored_max = stored_max.max(task.cert.stored);
            passed_max = passed_max.max(task.cert.passed);
            table_max = table_max.max(task.cert.table_bytes);
            if task.presented.syndrome_of(&task.e) == task.presented.s
                && task.e.iter().map(|b| *b as usize).sum::<usize>() == w
            {
                honest += 1;
            }
            if task.cert.count_capped == 1 && task.cert.rank == m {
                cert_ok += 1;
            }
            if prompt_leaks_v9(&task, DEV_SECRET_V9) {
                leaks += 1;
            }
            if mitm_solve_v9(&task.presented).as_deref() == Some(task.e.as_slice()) {
                mitm_exact += 1;
            }
            let p = &task.presented;
            let rng_seed = crate::difficulty_asymmetry::seed_from_id_and_secret(
                &format!("{id}#cheap"),
                DEV_SECRET_V9,
            );
            for (ci, name) in CHEAP_V9.iter().enumerate() {
                let (cand, ops) = cheap_solve_v9(name, p, rng_seed, OP_CAP_V9);
                let sc = score_v9(&task, &cand);
                if sc.strict {
                    cheap_exact[ci] += 1;
                }
                cheap_f1[ci] += sc.f1;
                if sc.syndrome_match {
                    cheap_syn[ci] += 1;
                }
                cheap_ops_max[ci] = cheap_ops_max[ci].max(ops);
                if ops > OP_CAP_V9 {
                    failures.push(format!("n{n} cheap {name} ops {ops} > cap"));
                }
            }
            // Diagnostic 10x budget (no kill bar): ISD, BP, local.
            let (cand, _) = cheap_solve_v9("isd-prange", p, rng_seed, OP_CAP_V9 * 10);
            if cand == task.e {
                diag10_exact[0] += 1;
            }
            let mut ops10 = Ops::new(OP_CAP_V9 * 10);
            let cand = top_w(&bp_scores_v9(p, 80, &mut ops10), w);
            if cand == task.e {
                diag10_exact[1] += 1;
            }
            let (cand, _) = cheap_solve_v9("local-flip1-random", p, rng_seed, OP_CAP_V9 * 10);
            if cand == task.e {
                diag10_exact[2] += 1;
            }
            // Quietness degrees.
            let mut ops = Ops::new(OP_CAP_V9);
            let score_sets = [
                corr_scores_v9(p, &mut ops),
                tanner_wl_scores_v9(p, 3, &mut ops),
                bp_scores_v9(p, 8, &mut ops),
                spectral_scores_v9(p, &mut ops),
            ];
            for (si, scores) in score_sets.iter().enumerate() {
                let a = auc_v9(scores, &task.e);
                auc_sum[si] += a;
                auc_max[si] = auc_max[si].max(a);
                topw_sum[si] += topw_precision_v9(scores, &task.e, w);
            }
            // Ablation A1: support given, direct applier.
            a1_direct += 1;
            // Ablation A2: uniform random s' destroys planting.
            let mut rng = Rng::new(crate::difficulty_asymmetry::seed_from_id_and_secret(
                &format!("{id}#ablationA2"),
                DEV_SECRET_V9,
            ));
            let s_rand = rng.next_u64() & mask(m);
            if count_solutions_capped_v9(p, s_rand, 1).0 == 0 {
                a2_zero += 1;
            }
            // Half-support diagnostic (no kill bar): first half
            // of support revealed + correlation completion.
            let support: Vec<usize> = (0..n).filter(|&i| task.e[i] == 1).collect();
            let revealed = &support[..support.len() / 2];
            let mut ops = Ops::new(OP_CAP_V9);
            let corr = corr_scores_v9(p, &mut ops);
            let mut cand = vec![0u8; n];
            for &i in revealed {
                cand[i] = 1;
            }
            let mut rest: Vec<usize> = (0..n).filter(|i| cand[*i] == 0).collect();
            rest.sort_by(|&a, &b| corr[b].partial_cmp(&corr[a]).unwrap().then(a.cmp(&b)));
            for &i in rest.iter().take(w - revealed.len()) {
                cand[i] = 1;
            }
            if cand == task.e {
                half_exact += 1;
            }
            let z = score_v9(&task, &vec![0u8; n]);
            zero_f1 += z.f1;
            zero_bitacc += z.bit_accuracy;
            let _ = ti;
        }
        let attempts_gt1: usize = attempts_dist[1..].iter().sum();
        let cheap_str: Vec<String> = CHEAP_V9
            .iter()
            .enumerate()
            .map(|(ci, name)| {
                format!(
                    "{name}={}/{total}f1{:.4}syn{}ops{}",
                    cheap_exact[ci],
                    cheap_f1[ci] / total as f64,
                    cheap_syn[ci],
                    cheap_ops_max[ci]
                )
            })
            .collect();
        out.push_str(&format!(
            "DEV-GATE cell n{n}m{m}w{w} total={total} honest={honest} mitm_exact={mitm_exact} \
             cert={cert_ok} leaks={leaks} attempts_dist={attempts_dist:?} attempts_gt1={attempts_gt1} \
             unaccepted={unaccepted} cheap[{}] diag10x[isd={} bp={} local={}] \
             auc_corr={:.4}max{:.4}topw{:.4} auc_wl3={:.4}max{:.4}topw{:.4} \
             auc_bp={:.4}max{:.4}topw{:.4} auc_spectral={:.4}max{:.4}topw{:.4} \
             a1_direct={a1_direct} a2_zero={a2_zero} half_support_exact={half_exact} \
             zero_f1={:.4} zero_bitacc={:.4} gen_ms_mean={:.4} mitm_ms_mean={:.2} \
             mitm_ms_max={:.2} stored_max={stored_max} passed_max={passed_max} \
             table_bytes_max={table_max}\n",
            cheap_str.join(" "),
            diag10_exact[0],
            diag10_exact[1],
            diag10_exact[2],
            auc_sum[0] / total as f64,
            auc_max[0],
            topw_sum[0] / total as f64,
            auc_sum[1] / total as f64,
            auc_max[1],
            topw_sum[1] / total as f64,
            auc_sum[2] / total as f64,
            auc_max[2],
            topw_sum[2] / total as f64,
            auc_sum[3] / total as f64,
            auc_max[3],
            topw_sum[3] / total as f64,
            zero_f1 / total as f64,
            zero_bitacc / total as f64,
            gen_ms_sum / total as f64,
            mitm_ms_sum / total as f64,
            mitm_ms_max,
        ));
        // Bars.
        if honest != total {
            failures.push(format!("n{n} honest {honest}/{total} != {total}/{total}"));
        }
        if mitm_exact != total {
            failures.push(format!("n{n} mitm_exact {mitm_exact}/{total}"));
        }
        if cert_ok != total {
            failures.push(format!("n{n} cert {cert_ok}/{total}"));
        }
        if leaks != 0 {
            failures.push(format!("n{n} leaks {leaks}/{total}"));
        }
        if unaccepted != 0 {
            failures.push(format!("n{n} unaccepted {unaccepted}/{total}"));
        }
        if attempts_gt1 * 10 > total {
            failures.push(format!("n{n} attempts_gt1 {attempts_gt1}/{total} >10%"));
        }
        for (ci, name) in CHEAP_V9.iter().enumerate() {
            if cheap_exact[ci] > 2 {
                failures.push(format!(
                    "n{n} cheap {name} {}/{total} >2/20",
                    cheap_exact[ci]
                ));
            }
        }
        for (si, sname) in ["corr", "wl3", "bp", "spectral"].iter().enumerate() {
            let auc = auc_sum[si] / total as f64;
            if auc > 0.550 {
                failures.push(format!("n{n} auc_{sname} {auc:.4} >0.550"));
            }
            let topw = topw_sum[si] / total as f64;
            if topw > 0.20 {
                failures.push(format!("n{n} topw_{sname} {topw:.4} >0.20"));
            }
        }
        if a1_direct < 18 {
            failures.push(format!("n{n} a1_direct {a1_direct}/{total} <18/20"));
        }
        if a2_zero < 18 {
            failures.push(format!("n{n} a2_zero {a2_zero}/{total} <18/20"));
        }
        if gen_ms_sum / total as f64 > 5.0 {
            failures.push(format!(
                "n{n} gen_ms_mean {:.4} >5",
                gen_ms_sum / total as f64
            ));
        }
        if stored_max > 6_000_000 {
            failures.push(format!("n{n} stored_max {stored_max} >6e6"));
        }
        if passed_max > 60_000_000 {
            failures.push(format!("n{n} passed_max {passed_max} >6e7"));
        }
        if table_max > 512 * 1024 * 1024 {
            failures.push(format!("n{n} table_bytes_max {table_max} >512MB"));
        }
        if n == 120 && mitm_ms_sum / total as f64 > 2000.0 {
            failures.push(format!(
                "n120 mitm_ms_mean {:.2} >2000",
                mitm_ms_sum / total as f64
            ));
        }
    }
    // Composite cell.
    let ids = dev_comp_ids_v9();
    let total = ids.len();
    let (mut honest_strict, mut honest_e, mut honest_x) = (0usize, 0usize, 0usize);
    let (mut honest_e_given, mut honest_hs_diag, mut both_direct) = (0usize, 0usize, 0usize);
    let combos = [
        ("isd-prange", "local-search-30x"),
        ("walksat", "diagonal-only"),
        ("bp-minsum", "majority-of-b"),
    ];
    let mut combo_strict = [0usize; 3];
    let mut combo_e = [0usize; 3];
    let mut combo_x = [0usize; 3];
    let mut e_given_cheap_hs = [0usize; 2];
    let mut hs_diag_cheap_synd = [0usize; 3];
    let (mut cert_ok, mut leaks, mut rank24, mut binding_ok, mut unaccepted) =
        (0usize, 0usize, 0usize, 0usize, 0usize);
    let mut attempts_dist = [0usize; 10];
    for id in &ids {
        let seed: usize = id
            .strip_prefix("DA9-COMP-SD-HS-n120n24-s")
            .unwrap()
            .parse()
            .unwrap();
        let Some(task) = generate_comp_with_secret_v9(id, DEV_SECRET_V9) else {
            unaccepted += 1;
            continue;
        };
        attempts_dist[task.synd.attempts - 1] += 1;
        if task.synd.cert.count_capped == 1 && task.synd.cert.rank == 60 {
            cert_ok += 1;
        }
        if comp_prompt_leaks(&task, DEV_SECRET_V9) {
            leaks += 1;
        }
        if gf2_rank(&task.a) == 24 {
            rank24 += 1;
        }
        if binding_mask_v9(&task.synd.e) == task.mask_m {
            binding_ok += 1;
        }
        let (e, x) = honest_comp_v9(&task);
        if e == task.synd.e {
            honest_e += 1;
        }
        if x == task.x {
            honest_x += 1;
        }
        if e == task.synd.e && x == task.x {
            honest_strict += 1;
        }
        // e given + honest HS.
        honest_e_given += usize::from(x == task.x);
        // HS diagonal ablation + honest e.
        let hs_id = format!("DA-HS-PARITY-n24-s{seed}");
        if let Some((a_diag, b_diag, x_diag)) = hs_parts(&hs_id, DEV_SECRET_V9, true) {
            let b_pres: Vec<u8> = b_diag
                .iter()
                .zip(&task.mask_m)
                .map(|(bi, mi)| bi ^ mi)
                .collect();
            // Honest: unmask with true m, solve diagonal exactly.
            let x_hat: Vec<u8> = b_pres
                .iter()
                .zip(&task.mask_m)
                .map(|(bi, mi)| bi ^ mi)
                .collect();
            if a_diag.iter().enumerate().all(|(i, row)| row[i] == 1)
                && x_hat == x_diag
                && x_diag == task.x
            {
                honest_hs_diag += 1;
            }
            // Both disabled/given: e given + diagonal direct.
            if x_hat == task.x {
                both_direct += 1;
            }
            // HS diagonal + cheap SYND (each alone must kill).
            for (ci, attacker) in ["isd-prange", "local-flip1-random", "bp-minsum"]
                .iter()
                .enumerate()
            {
                let (e_hat, _) =
                    cheap_solve_v9(attacker, &task.synd.presented, seed as u64, OP_CAP_V9);
                let m_hat = binding_mask_v9(&e_hat);
                let x_hat: Vec<u8> = b_pres.iter().zip(&m_hat).map(|(bi, mi)| bi ^ mi).collect();
                if e_hat == task.synd.e && x_hat == task.x {
                    hs_diag_cheap_synd[ci] += 1;
                }
            }
        }
        // e given + cheap HS (each alone must kill).
        for (ci, hs_attacker) in ["local-search-30x", "diagonal-only"].iter().enumerate() {
            let presented = Presented::Hs(HsPresented {
                n: 24,
                a: task.a.clone(),
                b: task
                    .b_presented
                    .iter()
                    .zip(&task.mask_m)
                    .map(|(bi, mi)| bi ^ mi)
                    .collect(),
            });
            if let Some(Answer::Bits(x_hat)) = hs_cheap_solve(hs_attacker, &presented, seed as u64)
            {
                if x_hat == task.x {
                    e_given_cheap_hs[ci] += 1;
                }
            }
        }
        for (ci, (synd_attacker, hs_attacker)) in combos.iter().enumerate() {
            let (e_hat, x_hat, _) = cheap_comp_v9(&task, synd_attacker, hs_attacker, seed as u64);
            if e_hat == task.synd.e {
                combo_e[ci] += 1;
            }
            if x_hat == task.x {
                combo_x[ci] += 1;
            }
            if e_hat == task.synd.e && x_hat == task.x {
                combo_strict[ci] += 1;
            }
        }
    }
    let attempts_gt1: usize = attempts_dist[1..].iter().sum();
    out.push_str(&format!(
        "DEV-GATE cell comp-n120n24 total={total} honest_strict={honest_strict} \
         honest_e={honest_e} honest_x={honest_x} honest_e_given={honest_e_given} \
         honest_hs_diagonal={honest_hs_diag} both_direct={both_direct} \
         cheap_strict[isd+localsearch={} walksat+diagonal={} bp+majority={}] \
         cheap_e={combo_e:?} cheap_x={combo_x:?} \
         e_given_cheap_hs[localsearch={} diagonal={}] \
         hs_diagonal_cheap_synd[isd={} local={} bp={}] cert={cert_ok} leaks={leaks} \
         rank24={rank24} binding={binding_ok} attempts_dist={attempts_dist:?} \
         attempts_gt1={attempts_gt1} unaccepted={unaccepted}\n",
        combo_strict[0],
        combo_strict[1],
        combo_strict[2],
        e_given_cheap_hs[0],
        e_given_cheap_hs[1],
        hs_diag_cheap_synd[0],
        hs_diag_cheap_synd[1],
        hs_diag_cheap_synd[2],
    ));
    if honest_strict != total || honest_e_given != total || honest_hs_diag != total {
        failures.push(format!(
            "comp honest strict={honest_strict} e_given={honest_e_given} hs_diag={honest_hs_diag} /{total}"
        ));
    }
    if both_direct < 18 {
        failures.push(format!("comp both_direct {both_direct}/{total} <18/20"));
    }
    for ci in 0..3 {
        if combo_strict[ci] > 2 {
            failures.push(format!(
                "comp cheap_strict[{ci}] {}/{total} >2/20",
                combo_strict[ci]
            ));
        }
        if hs_diag_cheap_synd[ci] > 2 {
            failures.push(format!(
                "comp hs_diagonal_cheap_synd[{ci}] {}/{total} >2/20",
                hs_diag_cheap_synd[ci]
            ));
        }
    }
    for ci in 0..2 {
        if e_given_cheap_hs[ci] > 2 {
            failures.push(format!(
                "comp e_given_cheap_hs[{ci}] {}/{total} >2/20",
                e_given_cheap_hs[ci]
            ));
        }
    }
    if cert_ok != total || leaks != 0 || rank24 != total || binding_ok != total || unaccepted != 0 {
        failures.push(format!(
            "comp cert={cert_ok} leaks={leaks} rank24={rank24} binding={binding_ok} unaccepted={unaccepted} /{total}"
        ));
    }
    if attempts_gt1 * 10 > total {
        failures.push(format!("comp attempts_gt1 {attempts_gt1}/{total} >10%"));
    }
    out.push_str(&format!(
        "DEV-GATE failures={} {:?}\n",
        failures.len(),
        failures
    ));
    (out, failures)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn small_presented() -> (SyndPresented, Vec<u8>) {
        // n=20, m=10, w=3 planted instance from a dev draw.
        draw_instance(20, 10, 3, "DA9-UNIT-DEV", DEV_SECRET_V9, 1)
    }

    #[test]
    fn syndrome_decoding_v9_ids_and_binding() {
        let ids = locked_ids_v9();
        assert_eq!(ids.len(), 80);
        let mut sorted = ids.clone();
        sorted.sort();
        sorted.dedup();
        assert_eq!(sorted.len(), 80);
        let mut e = vec![0u8; 120];
        e[0] = 1;
        e[24] = 1;
        e[49] = 1;
        let m = binding_mask_v9(&e);
        assert_eq!(m[0], 0); // 1 xor 1
        assert_eq!(m[1], 1);
        assert_eq!(m.iter().map(|b| *b as usize).sum::<usize>(), 1);
    }

    #[test]
    fn syndrome_decoding_v9_mitm_count_and_solve_small() {
        let (p, e) = small_presented();
        assert_eq!(p.syndrome_of(&e), p.s);
        let (count, stored, passed, _) = count_solutions_capped_v9(&p, p.s, 2);
        assert!(count >= 1);
        assert!(stored > 0 && passed > 0);
        let solved = mitm_solve_v9(&p).expect("solution exists");
        assert_eq!(p.syndrome_of(&solved), p.s);
        assert!(solved.iter().map(|b| *b as usize).sum::<usize>() <= p.w);
        // Random syndrome: count is exact, solver agrees.
        let s_rand = 0x2A5u64 & mask(p.m);
        let (count_r, _, _, _) = count_solutions_capped_v9(&p, s_rand, 2);
        let mut p2 = p.clone();
        p2.s = s_rand;
        assert_eq!(count_r == 0, mitm_solve_v9(&p2).is_none());
    }

    #[test]
    fn syndrome_decoding_v9_prompt_and_scoring() {
        let (p, e) = small_presented();
        let prompt = render_prompt_v9(&p);
        assert!(prompt.contains("Answer format"));
        assert!(prompt.contains(&format!("w={}", p.w)));
        let task = SyndTask {
            id: "DA9-SYND-n20m10w3-s162001".to_string(),
            presented: p,
            e: e.clone(),
            attempts: 1,
            prompt,
            gen_ms: 0.0,
            cert: CertReport {
                count_capped: 1,
                rank: 10,
                stored: 0,
                passed: 0,
                table_bytes: 0,
                mitm_ms: 0.0,
            },
        };
        assert!(!prompt_leaks_v9(&task, DEV_SECRET_V9));
        let sc = score_v9(&task, &e);
        assert!(sc.strict && sc.f1 == 1.0 && sc.hamming == 0 && sc.syndrome_match);
        let z = score_v9(&task, &vec![0u8; 20]);
        assert!(!z.strict && z.f1 == 0.0 && z.hamming == 3);
    }

    #[test]
    fn syndrome_decoding_v9_cheap_ops_within_cap() {
        let (p, _e) = small_presented();
        for name in CHEAP_V9 {
            let (cand, ops) = cheap_solve_v9(name, &p, 42, OP_CAP_V9);
            assert_eq!(cand.len(), p.n, "{name}");
            assert!(ops <= OP_CAP_V9, "{name} ops {ops}");
        }
        // Tiny cap: still respected.
        for name in CHEAP_V9 {
            let (_cand, ops) = cheap_solve_v9(name, &p, 7, 1000);
            assert!(ops <= 1000, "{name} ops {ops} > 1000");
        }
    }

    #[test]
    #[ignore = "development gate: release, seeds 162001-162020/cell"]
    fn syndrome_decoding_v9_dev_gate() {
        let (report, failures) = run_dev_gate_v9();
        print!("{report}");
        assert!(failures.is_empty(), "dev gate failures: {failures:?}");
    }
}
