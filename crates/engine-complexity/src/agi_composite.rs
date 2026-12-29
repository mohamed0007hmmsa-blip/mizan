//! AGI-necessity composite root (agi-composite-v1, 2026-12-28).
//!
//! Different root after the seven-family root was killed: the seven
//! techniques (secret sharing, opposite twins, coupling, branching,
//! greedy trap, compressed rule, representation transfer) are chained
//! in a per-task permuted order into ONE composite task. Stage `i`
//! produces a value `V_i` in `F_P`; stage `i+1` data is encoded with
//! `K = (A*V_i + B) mod P` (every data number `E = (plain + K) mod P`,
//! symbol tokens rotated by `K mod 26`, branch `TARGET` exception
//! `E = (plain + D*K) mod P` stated in its rule), so a wrong stage
//! value keys every later stage wrong: weakest-link composition.
//!
//! Schema markers are removed by construction / randomised per task:
//! no fixed reward values (graph edge numbers iid uniform in `F_P`),
//! no degree signatures (graph stages are k-regular bipartite between
//! layers, presentation order shuffled), no template cues (stage order
//! permuted, `P` randomised from {239, 241, 251}, cue symbol pair and
//! stage type codes randomised). The greedy stage value is a
//! random-weight checksum of the unique optimal path summed over
//! several boards, so a suboptimal path gives a near-uniform value;
//! the branch stage value is a path-count aggregate plus TARGET mod
//! `P` (count alone would be shift-invariant and resynchronise a
//! wrong-key chain), with no planted path. Declared redraws are only for uniqueness /
//! invertibility (coupling matrix invertible, polynomial x distinct,
//! greedy board unique optimum, simple regular bipartite graph);
//! no draw is rejected because a cheap/ablated/schema/local/
//! lookahead/beam solver would succeed.
//!
//! Certificates are HMAC-SHA256 under the caller secret key over task
//! id, seed commitment, size, prompt and ideal; verification re-parses
//! and re-solves the prompt and compares the ideal, so the certificate
//! is bound to the prompt content, the task id and the seed commitment
//! (replay under another seed/id fails). The scorer is exact: the
//! prompt states exactly one line `FINAL=<v>`, and trailing whitespace
//! or extra text is rejected. Duplicate task ids in a batch are
//! counted and not scored twice.
//!
//! ROOT KILLED (2026-12-28, held-out red): a beam-4 solver scoring
//! by cumulative total plus max-next-reward heuristic reached 17/100
//! at size L in greedy isolation, above the locked 10/100 bar
//! (beam-8: 49/100, graded). The greedy-separation and composite
//! necessity claims for this root are ROLLED BACK; this module stays
//! in the product only as a labelled killed-root artefact with its
//! honest/cert/leak properties, not as evidence of separation. See
//! `nextroot/REPORT.md` in the round docs.
//!
//! Honest boundary: necessity is DEFINITION-RELATIVE only (see
//! `rust/lean/AgiComposite.lean`); unconditional necessity and a single
//! unconditional posterior are refuted there. No theorem binds this
//! Rust module to capabilities: the soundness premise is open, no real
//! model is measured here, and no CLI/leaderboard caller calls this
//! API yet (module-in-crate, wiring incomplete). Product headline
//! stays refused: memorisation ruler pass 0/11, fail 11/11,
//! unknown 0/11.

use crate::agi_necessity::sha256;
use std::collections::BTreeSet;

/// The seven declared capability techniques, chained per task.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Technique {
    /// Secret sharing: sum all shares.
    Secret,
    /// Opposite twins: cue-sensitive selection.
    Twin,
    /// Coupling: coupled linear system.
    Coupling,
    /// Branching: global path-count aggregate.
    Branch,
    /// Greedy trap: optimal-path checksum over boards.
    Greedy,
    /// Compressed rule: polynomial induction.
    Compress,
    /// Representation transfer: iterated symbol map.
    Transfer,
}

impl Technique {
    /// All seven techniques.
    pub const ALL: [Technique; 7] = [
        Technique::Secret,
        Technique::Twin,
        Technique::Coupling,
        Technique::Branch,
        Technique::Greedy,
        Technique::Compress,
        Technique::Transfer,
    ];
    /// Locked technique name (engine-private; never in a prompt).
    pub fn name(self) -> &'static str {
        match self {
            Technique::Secret => "SECRET",
            Technique::Twin => "TWIN",
            Technique::Coupling => "COUPLING",
            Technique::Branch => "BRANCH",
            Technique::Greedy => "GREEDY",
            Technique::Compress => "COMPRESS",
            Technique::Transfer => "TRANSFER",
        }
    }
}

/// Locked task identifier, e.g. `AGIC-L-7007`. Engine-private.
pub fn task_id(size: usize, seed: usize) -> String {
    let tier = ["S", "M", "L"].get(size).copied().unwrap_or("?");
    format!("AGIC-{tier}-{seed}")
}

/// One issued composite task. `seed` and `task_id` are engine-private
/// and never appear in `prompt`.
#[derive(Clone, Debug)]
pub struct CompositeTask {
    /// Locked task id.
    pub task_id: String,
    /// Size tier 0/1/2.
    pub size: usize,
    /// Engine-private seed.
    pub seed: usize,
    /// Fair prompt text shown to the measured party.
    pub prompt: String,
    /// Certified ideal answer line, `FINAL=<v>`.
    pub ideal: String,
    /// HMAC-bound certificate (no witness, no ideal inside).
    pub certificate: String,
}

/// Encoded stage data exactly as parsed from the prompt. Attackers and
/// reviewers may use this; it contains only prompt-derived information.
#[derive(Clone, Debug, PartialEq)]
pub enum StageData {
    /// Encoded shares.
    Secret {
        /// Encoded share values.
        shares: Vec<i64>,
    },
    /// Encoded twin pairs with rotated cue symbols.
    Twin {
        /// Plain cue symbol that selects the first value.
        pick: char,
        /// (encoded a, encoded b, rotated cue) per pair.
        pairs: Vec<(i64, i64, char)>,
    },
    /// Encoded linear system.
    Coupling {
        /// Encoded matrix rows with encoded rhs appended per row.
        rows: Vec<Vec<i64>>,
        /// Encoded weights.
        weights: Vec<i64>,
    },
    /// Encoded branch graph.
    Branch {
        /// Layer width.
        w: usize,
        /// Depth (number of edges in a path).
        d: usize,
        /// Out-degree.
        k: usize,
        /// Start node in layer 0 (plain id).
        start: usize,
        /// (step, src, dst, encoded label) edges.
        edges: Vec<(usize, usize, usize, i64)>,
        /// Encoded target: plain + D*K mod P.
        target: i64,
    },
    /// Encoded greedy boards.
    Greedy {
        /// Layer width per board.
        w: usize,
        /// Depth per board.
        d: usize,
        /// Out-degree.
        k: usize,
        /// Start node per board (plain ids).
        starts: Vec<usize>,
        /// (board, step, src, dst, encoded reward) edges.
        edges: Vec<(usize, usize, usize, usize, i64)>,
        /// Encoded checksum weights per board per step.
        weights: Vec<Vec<i64>>,
    },
    /// Encoded polynomial points and query.
    Compress {
        /// Declared degree bound.
        deg: usize,
        /// Encoded (x, y) points.
        points: Vec<(i64, i64)>,
        /// Encoded query x.
        query: i64,
    },
    /// Rotated codebook/word and encoded values.
    Transfer {
        /// Iterations of the codebook map (plain).
        t: usize,
        /// Rotated (from, to) codebook pairs, 26 entries.
        codebook: Vec<(char, char)>,
        /// Rotated word.
        word: String,
        /// Encoded values for letters a..z.
        values: Vec<i64>,
    },
}

/// One parsed stage: header plus encoded data.
#[derive(Clone, Debug, PartialEq)]
pub struct ParsedStage {
    /// Technique identified by the rule keyword.
    pub technique: Technique,
    /// Prime modulus P.
    pub p: i64,
    /// Encoding multiplier A (0 for stage 1).
    pub a: i64,
    /// Encoding offset B (0 for stage 1).
    pub b: i64,
    /// Encoded data.
    pub data: StageData,
}

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self {
        Rng(seed ^ 0x9e37_79b9_7f4a_7c15)
    }
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + self.below((hi - lo) as u64) as i64
    }
    fn shuffle<T>(&mut self, v: &mut [T]) {
        for i in (1..v.len()).rev() {
            let j = self.below((i + 1) as u64) as usize;
            v.swap(i, j);
        }
    }
}

fn rng_for(size: usize, seed: usize, key: u128) -> Rng {
    let mut msg = Vec::with_capacity(48);
    msg.extend_from_slice(b"agi-composite-rng-v1");
    msg.extend_from_slice(&key.to_be_bytes());
    msg.extend_from_slice(&(size as u64).to_be_bytes());
    msg.extend_from_slice(&(seed as u64).to_be_bytes());
    let digest = sha256(&msg);
    let h = u64::from_be_bytes(digest[..8].try_into().expect("8 bytes"));
    let mut r = Rng::new(h);
    let _ = r.next();
    r
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// SHA-256 fingerprint of the 16 key bytes (commit before measurement,
/// reveal the key after: commit-reveal).
pub fn key_fingerprint(key: u128) -> String {
    hex(&sha256(&key.to_be_bytes()))
}

fn hmac_sha256(key: u128, msg: &[u8]) -> [u8; 32] {
    let mut k = [0u8; 64];
    k[..16].copy_from_slice(&key.to_be_bytes());
    let mut inner = Vec::with_capacity(64 + msg.len());
    inner.extend(k.iter().map(|b| b ^ 0x36));
    inner.extend_from_slice(msg);
    let ih = sha256(&inner);
    let mut outer = Vec::with_capacity(96);
    outer.extend(k.iter().map(|b| b ^ 0x5c));
    outer.extend_from_slice(&ih);
    sha256(&outer)
}

/// Seed commitment: HMAC over task id and seed. Reveals neither.
pub fn seed_commitment(key: u128, id: &str, seed: usize) -> String {
    let mut msg = Vec::new();
    msg.extend_from_slice(b"agi-composite-seed-v1|");
    msg.extend_from_slice(id.as_bytes());
    msg.push(b'|');
    msg.extend_from_slice(&(seed as u64).to_be_bytes());
    hex(&hmac_sha256(key, &msg))
}

fn certificate_for(key: u128, task: &CompositeTask) -> String {
    let sc = seed_commitment(key, &task.task_id, task.seed);
    let mut msg = Vec::new();
    msg.extend_from_slice(b"agi-composite-cert-v1|");
    msg.extend_from_slice(task.task_id.as_bytes());
    msg.push(b'|');
    msg.extend_from_slice(sc.as_bytes());
    msg.push(b'|');
    msg.extend_from_slice(&(task.size as u64).to_be_bytes());
    msg.push(b'|');
    msg.extend_from_slice(task.prompt.as_bytes());
    msg.push(b'|');
    msg.extend_from_slice(task.ideal.as_bytes());
    format!(
        "AGIC1;ID={};SC={};MAC={}",
        task.task_id,
        sc,
        hex(&hmac_sha256(key, &msg))
    )
}

fn ct_eq(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for i in 0..a.len() {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

fn modu(x: i64, p: i64) -> i64 {
    ((x % p) + p) % p
}

fn mod_inv(a: i64, p: i64) -> Option<i64> {
    let a = modu(a, p);
    if a == 0 {
        return None;
    }
    // Fermat: p prime in {239,241,251} for generated tasks; solver also
    // accepts only these P values, so this is exact.
    let mut r = 1i64;
    let mut base = a;
    let mut e = p - 2;
    while e > 0 {
        if e & 1 == 1 {
            r = r * base % p;
        }
        base = base * base % p;
        e >>= 1;
    }
    Some(r)
}

struct Params {
    shares: usize,
    pairs: usize,
    unknowns: usize,
    branch: (usize, usize, usize),
    greedy: (usize, usize, usize, usize),
    deg: usize,
    word_len: usize,
}

fn params(size: usize) -> Option<Params> {
    match size {
        0 => Some(Params {
            shares: 6,
            pairs: 6,
            unknowns: 6,
            branch: (8, 10, 2),
            greedy: (3, 8, 10, 3),
            deg: 5,
            word_len: 8,
        }),
        1 => Some(Params {
            shares: 10,
            pairs: 10,
            unknowns: 9,
            branch: (14, 16, 2),
            greedy: (4, 11, 13, 3),
            deg: 7,
            word_len: 12,
        }),
        2 => Some(Params {
            shares: 14,
            pairs: 14,
            unknowns: 12,
            branch: (20, 22, 2),
            greedy: (6, 13, 15, 3),
            deg: 9,
            word_len: 16,
        }),
        _ => None,
    }
}

/// Plain (decoded) stage, internal generation form. Reuses StageData
/// with plain values in place of encoded ones.
fn gen_plain(tech: Technique, p: i64, par: &Params, rng: &mut Rng) -> StageData {
    match tech {
        Technique::Secret => StageData::Secret {
            shares: (0..par.shares)
                .map(|_| rng.below(p as u64) as i64)
                .collect(),
        },
        Technique::Twin => {
            let letters: Vec<char> = (b'a'..=b'z').map(|c| c as char).collect();
            let i = rng.below(26) as usize;
            let mut j = rng.below(25) as usize;
            if j >= i {
                j += 1;
            }
            let (pick, other) = (letters[i], letters[j]);
            let pairs = (0..par.pairs)
                .map(|_| {
                    let a = rng.below(p as u64) as i64;
                    let mut b = rng.below((p - 1) as u64) as i64;
                    if b >= a {
                        b += 1;
                    }
                    let cue = if rng.below(2) == 0 { pick } else { other };
                    (a, b, cue)
                })
                .collect();
            StageData::Twin { pick, pairs }
        }
        Technique::Coupling => {
            let n = par.unknowns;
            loop {
                let rows: Vec<Vec<i64>> = (0..n)
                    .map(|_| (0..=n).map(|_| rng.below(p as u64) as i64).collect())
                    .collect();
                let weights: Vec<i64> = (0..n).map(|_| rng.range(1, p)).collect();
                let data = StageData::Coupling { rows, weights };
                if solve_plain(&data, p).is_some() {
                    return data;
                }
            }
        }
        Technique::Branch => {
            let (w, d, k) = par.branch;
            let edges = gen_regular_edges(w, d, k, rng)
                .into_iter()
                .map(|(s, u, v)| (s, u, v, rng.below(p as u64) as i64))
                .collect();
            StageData::Branch {
                w,
                d,
                k,
                start: rng.below(w as u64) as usize,
                edges,
                target: rng.below(p as u64) as i64,
            }
        }
        Technique::Greedy => {
            let (m, w, d, k) = par.greedy;
            loop {
                let starts: Vec<usize> = (0..m).map(|_| rng.below(w as u64) as usize).collect();
                let mut edges = Vec::new();
                for board in 0..m {
                    for (s, u, v) in gen_regular_edges(w, d, k, rng) {
                        edges.push((board, s, u, v, rng.below(p as u64) as i64));
                    }
                }
                let weights: Vec<Vec<i64>> = (0..m)
                    .map(|_| (0..d).map(|_| rng.range(1, p)).collect())
                    .collect();
                let data = StageData::Greedy {
                    w,
                    d,
                    k,
                    starts,
                    edges,
                    weights,
                };
                // Unique-optimum redraw only (declared).
                if solve_plain(&data, p).is_some() {
                    return data;
                }
            }
        }
        Technique::Compress => {
            let deg = par.deg;
            let coeffs: Vec<i64> = (0..=deg).map(|_| rng.below(p as u64) as i64).collect();
            let eval = |x: i64| -> i64 {
                let mut acc = 0i64;
                for c in coeffs.iter().rev() {
                    acc = modu(acc * x + c, p);
                }
                acc
            };
            let mut xs: Vec<i64> = Vec::new();
            while xs.len() < deg + 2 {
                let x = rng.below(p as u64) as i64;
                if !xs.contains(&x) {
                    xs.push(x);
                }
            }
            let query = xs.pop().expect("deg+2 values");
            let points = xs.iter().map(|&x| (x, eval(x))).collect();
            StageData::Compress { deg, points, query }
        }
        Technique::Transfer => {
            let mut perm: Vec<usize> = (0..26).collect();
            rng.shuffle(&mut perm);
            let codebook: Vec<(char, char)> = (0..26)
                .map(|i| ((b'a' + i as u8) as char, (b'a' + perm[i] as u8) as char))
                .collect();
            let word: String = (0..par.word_len)
                .map(|_| (b'a' + rng.below(26) as u8) as char)
                .collect();
            let values: Vec<i64> = (0..26).map(|_| rng.below(p as u64) as i64).collect();
            StageData::Transfer {
                t: 2 + rng.below(6) as usize,
                codebook,
                word,
                values,
            }
        }
    }
}

/// k-regular bipartite edges between consecutive layers of width w,
/// depth d steps: union of k random permutations per step, redrawn
/// per step if a source would repeat a target (simple graph only).
fn gen_regular_edges(w: usize, d: usize, k: usize, rng: &mut Rng) -> Vec<(usize, usize, usize)> {
    let mut out = Vec::with_capacity(d * w * k);
    for step in 0..d {
        loop {
            let mut seen = BTreeSet::new();
            let mut step_edges = Vec::with_capacity(w * k);
            let mut ok = true;
            for _ in 0..k {
                let mut perm: Vec<usize> = (0..w).collect();
                rng.shuffle(&mut perm);
                for (u, &v) in perm.iter().enumerate() {
                    if !seen.insert((u, v)) {
                        ok = false;
                    }
                    step_edges.push((step, u, v));
                }
            }
            if ok {
                out.extend(step_edges);
                break;
            }
        }
    }
    out
}

/// Solve one decoded (plain) stage. `None` if not uniquely solvable.
pub fn solve_plain(data: &StageData, p: i64) -> Option<i64> {
    match data {
        StageData::Secret { shares } => Some(modu(shares.iter().sum::<i64>(), p)),
        StageData::Twin { pick, pairs } => Some(modu(
            pairs
                .iter()
                .map(|(a, b, cue)| if cue == pick { *a } else { *b })
                .sum::<i64>(),
            p,
        )),
        StageData::Coupling { rows, weights } => {
            let n = weights.len();
            if rows.len() != n || rows.iter().any(|r| r.len() != n + 1) {
                return None;
            }
            let mut a: Vec<Vec<i64>> = rows
                .iter()
                .map(|r| r.iter().map(|&x| modu(x, p)).collect())
                .collect();
            for col in 0..n {
                let pivot = (col..n).find(|&r| a[r][col] != 0)?;
                a.swap(col, pivot);
                let inv = mod_inv(a[col][col], p)?;
                for j in col..=n {
                    a[col][j] = a[col][j] * inv % p;
                }
                for r in 0..n {
                    if r != col && a[r][col] != 0 {
                        let f = a[r][col];
                        for j in col..=n {
                            a[r][j] = modu(a[r][j] - f * a[col][j], p);
                        }
                    }
                }
            }
            Some(modu((0..n).map(|i| weights[i] * a[i][n]).sum::<i64>(), p))
        }
        StageData::Branch {
            w,
            d,
            start,
            edges,
            target,
            ..
        } => {
            // dp[node][sum] = path count mod P.
            let pu = p as usize;
            let mut dp = vec![vec![0i64; pu]; *w];
            dp[*start][0] = 1;
            for step in 0..*d {
                let mut ndp = vec![vec![0i64; pu]; *w];
                for &(s, u, v, label) in edges.iter().filter(|e| e.0 == step) {
                    let _ = s;
                    if u >= *w || v >= *w {
                        return None;
                    }
                    for sum in 0..pu {
                        if dp[u][sum] != 0 {
                            let ns = (sum as i64 + label).rem_euclid(p) as usize;
                            ndp[v][ns] = (ndp[v][ns] + dp[u][sum]) % p;
                        }
                    }
                }
                dp = ndp;
            }
            let t = modu(*target, p) as usize;
            // V = count + TARGET: the count alone is invariant under
            // the encoding shift (labels +delta, TARGET +D*delta),
            // which would resynchronise a wrong-key chain; adding
            // TARGET makes V shift by D*delta, so the error persists.
            Some(modu(dp.iter().map(|row| row[t]).sum::<i64>() + *target, p))
        }
        StageData::Greedy {
            w,
            d,
            starts,
            edges,
            weights,
            ..
        } => {
            let mut total = 0i64;
            for (board, &start) in starts.iter().enumerate() {
                // Forward DP: best total, optimal-path count (cap 2),
                // and checksum of an optimal path, per node.
                // state: Option<(best, count, checksum)>
                let mut state: Vec<Option<(i64, u8, i64)>> = vec![None; *w];
                state[start] = Some((0, 1, 0));
                for step in 0..*d {
                    let mut next: Vec<Option<(i64, u8, i64)>> = vec![None; *w];
                    for &(b, s, u, v, reward) in
                        edges.iter().filter(|e| e.0 == board && e.1 == step)
                    {
                        let _ = (b, s);
                        if u >= *w || v >= *w {
                            return None;
                        }
                        if let Some((best, count, check)) = state[u] {
                            let cand = (
                                best + reward,
                                count,
                                modu(check + weights[board][step] * (v as i64 + 1), p),
                            );
                            match &mut next[v] {
                                None => next[v] = Some(cand),
                                Some(cur) => {
                                    if cand.0 > cur.0 {
                                        *cur = cand;
                                    } else if cand.0 == cur.0 {
                                        cur.1 = (cur.1 + cand.1).min(2);
                                    }
                                }
                            }
                        }
                    }
                    state = next;
                }
                let mut best: Option<(i64, u8, i64)> = None;
                for st in state.into_iter().flatten() {
                    match &mut best {
                        None => best = Some(st),
                        Some(cur) => {
                            if st.0 > cur.0 {
                                *cur = st;
                            } else if st.0 == cur.0 {
                                cur.1 = (cur.1 + st.1).min(2);
                            }
                        }
                    }
                }
                let (_, count, check) = best?;
                if count != 1 {
                    return None; // optimum not unique
                }
                total = modu(total + check, p);
            }
            Some(total)
        }
        StageData::Compress { deg, points, query } => {
            if points.len() != deg + 1 {
                return None;
            }
            let mut xs = BTreeSet::new();
            for (x, _) in points {
                if !xs.insert(modu(*x, p)) {
                    return None;
                }
            }
            // Lagrange interpolation at query.
            let q = modu(*query, p);
            let mut acc = 0i64;
            for (i, (xi, yi)) in points.iter().enumerate() {
                let xi = modu(*xi, p);
                if q == xi {
                    return Some(modu(*yi, p));
                }
                let mut num = 1i64;
                let mut den = 1i64;
                for (j, (xj, _)) in points.iter().enumerate() {
                    if i != j {
                        let xj = modu(*xj, p);
                        num = num * modu(q - xj, p) % p;
                        den = den * modu(xi - xj, p) % p;
                    }
                }
                acc = modu(acc + modu(*yi, p) * num % p * mod_inv(den, p)?, p);
            }
            Some(acc)
        }
        StageData::Transfer {
            t,
            codebook,
            word,
            values,
        } => {
            if codebook.len() != 26 || values.len() != 26 {
                return None;
            }
            let mut map = [usize::MAX; 26];
            for (from, to) in codebook {
                if !from.is_ascii_lowercase() || !to.is_ascii_lowercase() {
                    return None;
                }
                let f = (*from as u8 - b'a') as usize;
                if map[f] != usize::MAX {
                    return None;
                }
                map[f] = (*to as u8 - b'a') as usize;
            }
            if map.contains(&usize::MAX) {
                return None;
            }
            let mut acc = 0i64;
            for ch in word.chars() {
                if !ch.is_ascii_lowercase() {
                    return None;
                }
                let mut idx = (ch as u8 - b'a') as usize;
                for _ in 0..*t {
                    idx = map[idx];
                }
                acc = modu(acc + values[idx], p);
            }
            Some(acc)
        }
    }
}

fn rotate(ch: char, by: i64) -> char {
    let v = (ch as i64 - 'a' as i64 + by).rem_euclid(26);
    (b'a' + v as u8) as char
}

/// Decode encoded stage data with key K into plain data.
pub fn decode_stage(data: &StageData, p: i64, k: i64) -> StageData {
    transform_stage(data, p, -k)
}

/// Shift stage data by `delta`: data numbers +delta mod P, symbols
/// rotated by delta mod 26, branch target +D*delta mod P. Encoding
/// is delta = K, decoding is delta = -K. (Passing `P-K` instead of
/// `-K` would corrupt symbol rotation, since P mod 26 != 0.)
fn transform_stage(data: &StageData, p: i64, delta: i64) -> StageData {
    let dec = |e: i64| modu(e + delta, p);
    let sym = |c: char| rotate(c, delta);
    match data {
        StageData::Secret { shares } => StageData::Secret {
            shares: shares.iter().map(|&e| dec(e)).collect(),
        },
        StageData::Twin { pick, pairs } => StageData::Twin {
            pick: *pick,
            pairs: pairs
                .iter()
                .map(|(a, b, c)| (dec(*a), dec(*b), sym(*c)))
                .collect(),
        },
        StageData::Coupling { rows, weights } => StageData::Coupling {
            rows: rows
                .iter()
                .map(|r| r.iter().map(|&e| dec(e)).collect())
                .collect(),
            weights: weights.iter().map(|&e| dec(e)).collect(),
        },
        StageData::Branch {
            w,
            d,
            k: kk,
            start,
            edges,
            target,
        } => StageData::Branch {
            w: *w,
            d: *d,
            k: *kk,
            start: *start,
            edges: edges
                .iter()
                .map(|&(s, u, v, e)| (s, u, v, dec(e)))
                .collect(),
            target: modu(target + (*d as i64) * delta, p),
        },
        StageData::Greedy {
            w,
            d,
            k: kk,
            starts,
            edges,
            weights,
        } => StageData::Greedy {
            w: *w,
            d: *d,
            k: *kk,
            starts: starts.clone(),
            edges: edges
                .iter()
                .map(|&(b, s, u, v, e)| (b, s, u, v, dec(e)))
                .collect(),
            weights: weights
                .iter()
                .map(|row| row.iter().map(|&e| dec(e)).collect())
                .collect(),
        },
        StageData::Compress { deg, points, query } => StageData::Compress {
            deg: *deg,
            points: points.iter().map(|(x, y)| (dec(*x), dec(*y))).collect(),
            query: dec(*query),
        },
        StageData::Transfer {
            t,
            codebook,
            word,
            values,
        } => StageData::Transfer {
            t: *t,
            codebook: codebook.iter().map(|(f, to)| (sym(*f), sym(*to))).collect(),
            word: word.chars().map(sym).collect(),
            values: values.iter().map(|&e| dec(e)).collect(),
        },
    }
}

fn encode_stage(data: &StageData, p: i64, k: i64) -> StageData {
    transform_stage(data, p, k)
}

fn render_stage(
    idx: usize,
    code: &str,
    p: i64,
    a: i64,
    b: i64,
    data: &StageData,
    rng: &mut Rng,
) -> String {
    let mut s = format!("STAGE {} TYPE {} P={} A={} B={}\n", idx + 1, code, p, a, b);
    match data {
        StageData::Secret { shares } => {
            s.push_str("RULE shares-sum: V = (sum of the shares) mod P. The shares are the data numbers on the DATA line.\n");
            let nums: Vec<String> = shares.iter().map(|v| v.to_string()).collect();
            s.push_str(&format!("DATA {}\n", nums.join(" ")));
        }
        StageData::Twin { pick, pairs } => {
            s.push_str(&format!(
                "RULE cue-pairs: each PAIR line is a b cue. After decoding, if cue = {pick} select a, otherwise select b. V = (sum of selected values) mod P.\n"
            ));
            let mut lines: Vec<String> = pairs
                .iter()
                .map(|(a, b, c)| format!("PAIR {a} {b} {c}"))
                .collect();
            rng.shuffle(&mut lines);
            for l in lines {
                s.push_str(&l);
                s.push('\n');
            }
        }
        StageData::Coupling { rows, weights } => {
            let n = weights.len();
            s.push_str(&format!(
                "RULE linear-system: {n} unknowns x1..x{n}. Each ROW line is c1 .. c{n} rhs meaning c1*x1 + .. + c{n}*x{n} = rhs (mod P), after decoding. The system has exactly one solution. V = (w1*x1 + .. + w{n}*x{n}) mod P with w from the WEIGHTS line, after decoding.\n"
            ));
            let mut lines: Vec<String> = rows
                .iter()
                .map(|r| {
                    format!(
                        "ROW {}",
                        r.iter()
                            .map(|v| v.to_string())
                            .collect::<Vec<_>>()
                            .join(" ")
                    )
                })
                .collect();
            rng.shuffle(&mut lines);
            for l in lines {
                s.push_str(&l);
                s.push('\n');
            }
            s.push_str(&format!(
                "WEIGHTS {}\n",
                weights
                    .iter()
                    .map(|v| v.to_string())
                    .collect::<Vec<_>>()
                    .join(" ")
            ));
        }
        StageData::Branch {
            w,
            d,
            k,
            start,
            edges,
            target,
        } => {
            s.push_str(&format!(
                "RULE path-count: layers 0..{d} each have nodes 0..{}. Each EDGE line is step src followed by dst:label pairs: edges from src in layer step to each dst in layer step+1 with that label. Every node except in the last layer has exactly {k} outgoing edges and every node except in layer 0 has exactly {k} incoming edges. A path is {d} edges, one per step in order, starting at node {start} in layer 0. Exception to the encoding rule: TARGET is encoded as (plain + {d}*K) mod P. V = (number of paths whose decoded labels sum to the plain TARGET modulo P, plus the plain TARGET) modulo P.\n",
                w - 1
            ));
            let mut lines: Vec<String> = Vec::new();
            for step in 0..*d {
                for u in 0..*w {
                    let pairs: Vec<String> = edges
                        .iter()
                        .filter(|e| e.0 == step && e.1 == u)
                        .map(|e| format!("{}:{}", e.2, e.3))
                        .collect();
                    lines.push(format!("EDGE {step} {u} {}", pairs.join(" ")));
                }
            }
            rng.shuffle(&mut lines);
            for l in lines {
                s.push_str(&l);
                s.push('\n');
            }
            s.push_str(&format!("TARGET {target}\n"));
        }
        StageData::Greedy {
            w,
            d,
            k,
            starts,
            edges,
            weights,
        } => {
            let m = starts.len();
            s.push_str(&format!(
                "RULE best-path-checksum: {m} boards, each with layers 0..{d} of nodes 0..{}. Each EDGE line is board step src followed by dst:reward pairs. Every node except in the last layer has exactly {k} outgoing edges and every node except in layer 0 has exactly {k} incoming edges, per board. Board b starts at the b-th node on the STARTS line (boards counted from 0). On each board there is exactly one path of {d} edges, one per step in order from the start, with maximum total decoded reward. WEIGHTS b gives {d} weights, one per step. V = (sum over boards and steps of weight[step] * (node reached at that step + 1)) mod P, using decoded weights and the maximum-reward path of each board.\n",
                w - 1
            ));
            s.push_str(&format!(
                "STARTS {}\n",
                starts
                    .iter()
                    .map(|v| v.to_string())
                    .collect::<Vec<_>>()
                    .join(" ")
            ));
            let mut lines: Vec<String> = Vec::new();
            for board in 0..m {
                for step in 0..*d {
                    for u in 0..*w {
                        let pairs: Vec<String> = edges
                            .iter()
                            .filter(|e| e.0 == board && e.1 == step && e.2 == u)
                            .map(|e| format!("{}:{}", e.3, e.4))
                            .collect();
                        lines.push(format!("EDGE {board} {step} {u} {}", pairs.join(" ")));
                    }
                }
            }
            rng.shuffle(&mut lines);
            for l in lines {
                s.push_str(&l);
                s.push('\n');
            }
            for (b, row) in weights.iter().enumerate() {
                s.push_str(&format!(
                    "WEIGHTS {b} {}\n",
                    row.iter()
                        .map(|v| v.to_string())
                        .collect::<Vec<_>>()
                        .join(" ")
                ));
            }
        }
        StageData::Compress { deg, points, query } => {
            s.push_str(&format!(
                "RULE poly-eval: each POINT line is x y, after decoding. There is exactly one polynomial of degree at most {deg} over the field mod P passing through all points. V = its value at the decoded QUERY x, modulo P.\n"
            ));
            let mut lines: Vec<String> = points
                .iter()
                .map(|(x, y)| format!("POINT {x} {y}"))
                .collect();
            rng.shuffle(&mut lines);
            for l in lines {
                s.push_str(&l);
                s.push('\n');
            }
            s.push_str(&format!("QUERY {query}\n"));
        }
        StageData::Transfer {
            t,
            codebook,
            word,
            values,
        } => {
            s.push_str(&format!(
                "RULE symbol-map: the CB line gives a codebook from>to for every letter a..z, after decoding symbols. Apply the codebook {t} times to each letter of the decoded WORD. VALUES gives a number for each letter a..z in order, after decoding. V = (sum of VALUES of the resulting letters) mod P.\n"
            ));
            let mut pairs: Vec<String> =
                codebook.iter().map(|(f, to)| format!("{f}>{to}")).collect();
            rng.shuffle(&mut pairs);
            s.push_str(&format!("CB {}\n", pairs.join(" ")));
            s.push_str(&format!("WORD {word}\n"));
            s.push_str(&format!(
                "VALUES {}\n",
                values
                    .iter()
                    .map(|v| v.to_string())
                    .collect::<Vec<_>>()
                    .join(" ")
            ));
        }
    }
    s.push_str(&format!("END STAGE {}\n", idx + 1));
    s
}

/// Issue one composite task. `None` for an invalid size tier.
pub fn issue_task(key: u128, size: usize, seed: usize) -> Option<CompositeTask> {
    let par = params(size)?;
    let mut rng = rng_for(size, seed, key);
    let p = [239i64, 241, 251][rng.below(3) as usize];
    let mut order = Technique::ALL;
    rng.shuffle(&mut order);
    let mut codes: Vec<String> = Vec::new();
    while codes.len() < 7 {
        let code: String = (0..3)
            .map(|_| (b'a' + rng.below(26) as u8) as char)
            .collect();
        if !codes.contains(&code) {
            codes.push(code);
        }
    }
    let mut prompt = String::from(
        "COMPOSITE TASK\n\
         Solve the 7 stages in order. Each stage produces a value V between 0 and P-1 inclusive, where P is in the stage header.\n\
         Stage 1 has A=0 and B=0, so its data is plain. For each later stage, data numbers are encoded: E = (plain + K) mod P where K = (A*Vprev + B) mod P, Vprev is the previous stage value, and A and B are in the stage header. Decode each data number by subtracting K modulo P. Symbol tokens in data are rotated forward by K mod 26 letters in a..z; decode by rotating back. Header numbers, rule numbers and node ids are plain, not encoded. The one exception is stated in the stage rule when it applies.\n\
         Answer with exactly one line: FINAL=<value of stage 7>\n\
         No other text and no trailing spaces.\n",
    );
    let mut vprev = 0i64;
    for (idx, tech) in order.iter().enumerate() {
        let plain = gen_plain(*tech, p, &par, &mut rng);
        let v = solve_plain(&plain, p).expect("generated stage uniquely solvable");
        let (a, b) = if idx == 0 {
            (0, 0)
        } else {
            (rng.range(1, p), rng.below(p as u64) as i64)
        };
        let k = modu(a * vprev + b, p);
        let encoded = encode_stage(&plain, p, k);
        prompt.push_str(&render_stage(idx, &codes[idx], p, a, b, &encoded, &mut rng));
        vprev = v;
    }
    let mut task = CompositeTask {
        task_id: task_id(size, seed),
        size,
        seed,
        prompt,
        ideal: format!("FINAL={vprev}"),
        certificate: String::new(),
    };
    task.certificate = certificate_for(key, &task);
    Some(task)
}

/// Issue the locked batch: 3 sizes x seeds 7000..7039 = 120 tasks.
pub fn issue_locked_batch(key: u128) -> Vec<CompositeTask> {
    let mut out = Vec::with_capacity(120);
    for size in 0..3 {
        for seed in 7000..7040 {
            out.push(issue_task(key, size, seed).expect("valid size"));
        }
    }
    out
}

/// Parse a composite prompt into encoded stages. Strict: unknown or
/// duplicate lines, out-of-range numbers and wrong counts are rejected.
pub fn parse_prompt(prompt: &str) -> Option<Vec<ParsedStage>> {
    let lines: Vec<&str> = prompt.lines().collect();
    let mut i = 0usize;
    let mut stages = Vec::new();
    while i < lines.len() {
        let line = lines[i];
        if !line.starts_with("STAGE ") {
            i += 1;
            continue;
        }
        // STAGE n TYPE code P=p A=a B=b
        let toks: Vec<&str> = line.split_whitespace().collect();
        if toks.len() != 7 || toks[2] != "TYPE" {
            return None;
        }
        let n: usize = toks[1].parse().ok()?;
        if n != stages.len() + 1 {
            return None;
        }
        let p: i64 = toks[4].strip_prefix("P=")?.parse().ok()?;
        if ![239, 241, 251].contains(&p) {
            return None;
        }
        let a: i64 = toks[5].strip_prefix("A=")?.parse().ok()?;
        let b: i64 = toks[6].strip_prefix("B=")?.parse().ok()?;
        if !(0..p).contains(&a) || !(0..p).contains(&b) {
            return None;
        }
        i += 1;
        let rule = lines.get(i)?;
        let rule = rule.strip_prefix("RULE ")?;
        let keyword = rule.split(':').next()?;
        i += 1;
        let mut data_lines: Vec<&str> = Vec::new();
        while i < lines.len() && !lines[i].starts_with("END STAGE") {
            data_lines.push(lines[i]);
            i += 1;
        }
        if i >= lines.len() || lines[i] != format!("END STAGE {n}") {
            return None;
        }
        i += 1;
        let (technique, data) = parse_stage_data(keyword, rule, &data_lines, p)?;
        stages.push(ParsedStage {
            technique,
            p,
            a,
            b,
            data,
        });
    }
    if stages.len() != 7 {
        return None;
    }
    // Stage 1 plain; later A nonzero; one P throughout; all 7 techniques.
    if stages[0].a != 0 || stages[0].b != 0 {
        return None;
    }
    let p = stages[0].p;
    let mut seen = BTreeSet::new();
    for (idx, st) in stages.iter().enumerate() {
        if st.p != p || (idx > 0 && st.a == 0) {
            return None;
        }
        if !seen.insert(st.technique.name()) {
            return None;
        }
    }
    Some(stages)
}

fn nums(toks: &[&str], p: i64) -> Option<Vec<i64>> {
    let mut out = Vec::new();
    for t in toks {
        let v: i64 = t.parse().ok()?;
        if !(0..p).contains(&v) {
            return None;
        }
        out.push(v);
    }
    Some(out)
}

fn rule_usize(rule: &str, marker: &str) -> Option<usize> {
    // Extract the integer right after `marker` in the rule text. The
    // generator writes dimensions in fixed positions; reviewers use
    // their own parsers, this one only needs to read its own format.
    let pos = rule.find(marker)? + marker.len();
    let rest = &rule[pos..];
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse().ok()
}

fn parse_stage_data(
    keyword: &str,
    rule: &str,
    lines: &[&str],
    p: i64,
) -> Option<(Technique, StageData)> {
    match keyword {
        "shares-sum" => {
            if lines.len() != 1 {
                return None;
            }
            let toks: Vec<&str> = lines[0].split_whitespace().collect();
            if toks.first() != Some(&"DATA") || toks.len() < 2 {
                return None;
            }
            Some((
                Technique::Secret,
                StageData::Secret {
                    shares: nums(&toks[1..], p)?,
                },
            ))
        }
        "cue-pairs" => {
            // "... if cue = X select a ..."
            let pos = rule.find("if cue = ")? + "if cue = ".len();
            let pick = rule[pos..].chars().next()?;
            if !pick.is_ascii_lowercase() {
                return None;
            }
            let mut pairs = Vec::new();
            for line in lines {
                let toks: Vec<&str> = line.split_whitespace().collect();
                if toks.len() != 4 || toks[0] != "PAIR" {
                    return None;
                }
                let v = nums(&toks[1..3], p)?;
                let cue: Vec<char> = toks[3].chars().collect();
                if cue.len() != 1 || !cue[0].is_ascii_lowercase() {
                    return None;
                }
                pairs.push((v[0], v[1], cue[0]));
            }
            if pairs.is_empty() {
                return None;
            }
            Some((Technique::Twin, StageData::Twin { pick, pairs }))
        }
        "linear-system" => {
            let n = rule_usize(rule, "linear-system: ")?;
            let mut rows = Vec::new();
            let mut weights = None;
            for line in lines {
                let toks: Vec<&str> = line.split_whitespace().collect();
                match toks.first() {
                    Some(&"ROW") => {
                        if toks.len() != n + 2 {
                            return None;
                        }
                        rows.push(nums(&toks[1..], p)?);
                    }
                    Some(&"WEIGHTS") => {
                        if weights.is_some() || toks.len() != n + 1 {
                            return None;
                        }
                        weights = Some(nums(&toks[1..], p)?);
                    }
                    _ => return None,
                }
            }
            if rows.len() != n {
                return None;
            }
            Some((
                Technique::Coupling,
                StageData::Coupling {
                    rows,
                    weights: weights?,
                },
            ))
        }
        "path-count" => {
            // layers 0..D each have nodes 0..W-1 ... exactly K outgoing
            // ... starting at node S ... path is D edges
            let d = rule_usize(rule, "layers 0..")?;
            let w = rule_usize(rule, "nodes 0..")? + 1;
            let k = rule_usize(rule, "exactly ")?;
            let start = rule_usize(rule, "starting at node ")?;
            if start >= w || d == 0 || k == 0 || k > w {
                return None;
            }
            let mut edges = Vec::new();
            let mut seen = BTreeSet::new();
            let mut target = None;
            for line in lines {
                let toks: Vec<&str> = line.split_whitespace().collect();
                match toks.first() {
                    Some(&"EDGE") => {
                        if toks.len() != 3 + k {
                            return None;
                        }
                        let step: usize = toks[1].parse().ok()?;
                        let src: usize = toks[2].parse().ok()?;
                        if step >= d || src >= w {
                            return None;
                        }
                        for pair in &toks[3..] {
                            let (dst_s, label_s) = pair.split_once(':')?;
                            let dst: usize = dst_s.parse().ok()?;
                            let label = nums(&[label_s], p)?[0];
                            if dst >= w || !seen.insert((step, src, dst)) {
                                return None;
                            }
                            edges.push((step, src, dst, label));
                        }
                    }
                    Some(&"TARGET") => {
                        if target.is_some() || toks.len() != 2 {
                            return None;
                        }
                        target = Some(nums(&toks[1..2], p)?[0]);
                    }
                    _ => return None,
                }
            }
            if edges.len() != d * w * k {
                return None;
            }
            // Regularity: out-degree k everywhere, in-degree k after layer 0.
            let mut out_deg = vec![vec![0usize; w]; d];
            let mut in_deg = vec![vec![0usize; w]; d];
            for &(step, src, dst, _) in &edges {
                out_deg[step][src] += 1;
                in_deg[step][dst] += 1;
            }
            if out_deg.iter().flatten().any(|&x| x != k) || in_deg.iter().flatten().any(|&x| x != k)
            {
                return None;
            }
            Some((
                Technique::Branch,
                StageData::Branch {
                    w,
                    d,
                    k,
                    start,
                    edges,
                    target: target?,
                },
            ))
        }
        "best-path-checksum" => {
            let m = rule_usize(rule, "best-path-checksum: ")?;
            let d = rule_usize(rule, "layers 0..")?;
            let w = rule_usize(rule, "nodes 0..")? + 1;
            let k = rule_usize(rule, "exactly ")?;
            if m == 0 || d == 0 || k == 0 || k > w {
                return None;
            }
            let mut starts = None;
            let mut edges = Vec::new();
            let mut seen = BTreeSet::new();
            let mut weights: Vec<Option<Vec<i64>>> = vec![None; m];
            for line in lines {
                let toks: Vec<&str> = line.split_whitespace().collect();
                match toks.first() {
                    Some(&"STARTS") => {
                        if starts.is_some() || toks.len() != m + 1 {
                            return None;
                        }
                        let mut ss = Vec::new();
                        for t in &toks[1..] {
                            let v: usize = t.parse().ok()?;
                            if v >= w {
                                return None;
                            }
                            ss.push(v);
                        }
                        starts = Some(ss);
                    }
                    Some(&"EDGE") => {
                        if toks.len() != 4 + k {
                            return None;
                        }
                        let board: usize = toks[1].parse().ok()?;
                        let step: usize = toks[2].parse().ok()?;
                        let src: usize = toks[3].parse().ok()?;
                        if board >= m || step >= d || src >= w {
                            return None;
                        }
                        for pair in &toks[4..] {
                            let (dst_s, reward_s) = pair.split_once(':')?;
                            let dst: usize = dst_s.parse().ok()?;
                            let reward = nums(&[reward_s], p)?[0];
                            if dst >= w || !seen.insert((board, step, src, dst)) {
                                return None;
                            }
                            edges.push((board, step, src, dst, reward));
                        }
                    }
                    Some(&"WEIGHTS") => {
                        if toks.len() != d + 2 {
                            return None;
                        }
                        let board: usize = toks[1].parse().ok()?;
                        if board >= m || weights[board].is_some() {
                            return None;
                        }
                        weights[board] = Some(nums(&toks[2..], p)?);
                    }
                    _ => return None,
                }
            }
            if edges.len() != m * d * w * k {
                return None;
            }
            let mut out_deg = vec![vec![vec![0usize; w]; d]; m];
            let mut in_deg = vec![vec![vec![0usize; w]; d]; m];
            for &(board, step, src, dst, _) in &edges {
                out_deg[board][step][src] += 1;
                in_deg[board][step][dst] += 1;
            }
            if out_deg.iter().flatten().flatten().any(|&x| x != k)
                || in_deg.iter().flatten().flatten().any(|&x| x != k)
            {
                return None;
            }
            let weights: Option<Vec<Vec<i64>>> = weights.into_iter().collect();
            Some((
                Technique::Greedy,
                StageData::Greedy {
                    w,
                    d,
                    k,
                    starts: starts?,
                    edges,
                    weights: weights?,
                },
            ))
        }
        "poly-eval" => {
            let deg = rule_usize(rule, "degree at most ")?;
            let mut points = Vec::new();
            let mut query = None;
            for line in lines {
                let toks: Vec<&str> = line.split_whitespace().collect();
                match toks.first() {
                    Some(&"POINT") => {
                        if toks.len() != 3 {
                            return None;
                        }
                        let v = nums(&toks[1..3], p)?;
                        points.push((v[0], v[1]));
                    }
                    Some(&"QUERY") => {
                        if query.is_some() || toks.len() != 2 {
                            return None;
                        }
                        query = Some(nums(&toks[1..2], p)?[0]);
                    }
                    _ => return None,
                }
            }
            if points.len() != deg + 1 {
                return None;
            }
            Some((
                Technique::Compress,
                StageData::Compress {
                    deg,
                    points,
                    query: query?,
                },
            ))
        }
        "symbol-map" => {
            let t = rule_usize(rule, "Apply the codebook ")?;
            let mut codebook = Vec::new();
            let mut word = None;
            let mut values = None;
            for line in lines {
                let toks: Vec<&str> = line.split_whitespace().collect();
                match toks.first() {
                    Some(&"CB") => {
                        if !codebook.is_empty() || toks.len() != 27 {
                            return None;
                        }
                        for tok in &toks[1..] {
                            let cs: Vec<char> = tok.chars().collect();
                            if cs.len() != 3
                                || cs[1] != '>'
                                || !cs[0].is_ascii_lowercase()
                                || !cs[2].is_ascii_lowercase()
                            {
                                return None;
                            }
                            codebook.push((cs[0], cs[2]));
                        }
                    }
                    Some(&"WORD") => {
                        if word.is_some() || toks.len() != 2 {
                            return None;
                        }
                        if !toks[1].chars().all(|c| c.is_ascii_lowercase()) || toks[1].is_empty() {
                            return None;
                        }
                        word = Some(toks[1].to_string());
                    }
                    Some(&"VALUES") => {
                        if values.is_some() || toks.len() != 27 {
                            return None;
                        }
                        values = Some(nums(&toks[1..], p)?);
                    }
                    _ => return None,
                }
            }
            if codebook.len() != 26 {
                return None;
            }
            Some((
                Technique::Transfer,
                StageData::Transfer {
                    t,
                    codebook,
                    word: word?,
                    values: values?,
                },
            ))
        }
        _ => None,
    }
}

/// Honest prompt-parsed solver: parse, decode the chain, solve each
/// stage. `None` if the prompt is invalid or a stage is not uniquely
/// solvable.
pub fn solve_prompt(prompt: &str) -> Option<String> {
    let stages = parse_prompt(prompt)?;
    let mut vprev = 0i64;
    for st in &stages {
        let k = modu(st.a * vprev + st.b, st.p);
        let plain = decode_stage(&st.data, st.p, k);
        vprev = solve_plain(&plain, st.p)?;
    }
    Some(format!("FINAL={vprev}"))
}

/// Stage values of the honest chain, for measurement/ablation harnesses.
pub fn stage_values(prompt: &str) -> Option<Vec<(Technique, i64)>> {
    let stages = parse_prompt(prompt)?;
    let mut vprev = 0i64;
    let mut out = Vec::new();
    for st in &stages {
        let k = modu(st.a * vprev + st.b, st.p);
        let plain = decode_stage(&st.data, st.p, k);
        vprev = solve_plain(&plain, st.p)?;
        out.push((st.technique, vprev));
    }
    Some(out)
}

/// Verify a certificate: re-parse and re-solve the prompt (ideal must
/// match the prompt-parsed solution), then check the HMAC bound to
/// task id + seed commitment + size + prompt + ideal, and that the
/// seed commitment matches the task's seed.
pub fn verify_certificate(key: u128, task: &CompositeTask) -> bool {
    verify_with_seed(key, task, task.seed)
}

/// Verify a certificate against an explicitly claimed seed: replaying
/// the same task under a different seed fails here.
pub fn verify_with_seed(key: u128, task: &CompositeTask, seed: usize) -> bool {
    if task.task_id != task_id(task.size, seed) {
        return false;
    }
    match solve_prompt(&task.prompt) {
        Some(ideal) if ideal == task.ideal => {}
        _ => return false,
    }
    let expected = certificate_for(
        key,
        &CompositeTask {
            seed,
            ..task.clone()
        },
    );
    ct_eq(&expected, &task.certificate)
}

/// Leak scan: prompt must not contain the ideal line, task id, seed
/// token, or key fingerprint.
pub fn prompt_leaks(key: u128, task: &CompositeTask) -> bool {
    task.prompt.contains(&task.ideal)
        || task.prompt.contains(&task.task_id)
        || task.prompt.contains(&key_fingerprint(key))
        || task
            .prompt
            .split(|c: char| !c.is_ascii_digit())
            .any(|tok| tok == task.seed.to_string())
}

/// Batch scoring report.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ScoreReport {
    /// Tasks scored (first occurrence of each task id, cert valid).
    pub scored: usize,
    /// Exactly-correct answers among scored.
    pub correct: usize,
    /// Tasks rejected for certificate failure.
    pub cert_failures: usize,
    /// Duplicate task ids rejected (not scored twice).
    pub duplicate_ids: usize,
    /// Answers missing or not exactly the ideal line form.
    pub invalid_answers: usize,
}

/// Score a batch exactly: certificate must verify, duplicate task ids
/// are rejected, answers must equal the ideal line byte for byte
/// (trailing whitespace / extra text is wrong, per the prompt).
pub fn score_batch(key: u128, tasks: &[CompositeTask], answers: &[String]) -> ScoreReport {
    let mut report = ScoreReport::default();
    let mut seen = BTreeSet::new();
    for (i, task) in tasks.iter().enumerate() {
        if !seen.insert(task.task_id.clone()) {
            report.duplicate_ids += 1;
            continue;
        }
        if !verify_certificate(key, task) {
            report.cert_failures += 1;
            continue;
        }
        report.scored += 1;
        match answers.get(i) {
            Some(ans) if ans == &task.ideal => report.correct += 1,
            Some(ans) if is_final_form(ans) => {}
            _ => report.invalid_answers += 1,
        }
    }
    report
}

fn is_final_form(ans: &str) -> bool {
    match ans.strip_prefix("FINAL=") {
        Some(rest) => !rest.is_empty() && rest.chars().all(|c| c.is_ascii_digit()),
        None => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Declared public fixture key: proves nothing about a secret key.
    const FIXTURE_KEY: u128 = 0x0123_4567_89ab_cdef_0fed_cba9_8765_4321;

    #[test]
    fn locked_batch_honest_cert_unique_leak() {
        let tasks = issue_locked_batch(FIXTURE_KEY);
        assert_eq!(tasks.len(), 120);
        for task in &tasks {
            assert_eq!(
                solve_prompt(&task.prompt).as_deref(),
                Some(task.ideal.as_str()),
                "{}",
                task.task_id
            );
            assert!(verify_certificate(FIXTURE_KEY, task), "{}", task.task_id);
            assert!(!prompt_leaks(FIXTURE_KEY, task), "{}", task.task_id);
            let stages = parse_prompt(&task.prompt).expect("parse");
            assert_eq!(stages.len(), 7);
        }
    }

    #[test]
    fn certificate_replay_and_forgery_rejected() {
        let task = issue_task(FIXTURE_KEY, 2, 7000).expect("task");
        // Replay under another seed / id.
        assert!(!verify_with_seed(FIXTURE_KEY, &task, 7001));
        let mut t2 = task.clone();
        t2.seed = 7001;
        t2.task_id = task_id(2, 7001);
        assert!(!verify_certificate(FIXTURE_KEY, &t2));
        // Mutated ideal, prompt, certificate, wrong key.
        let mut t3 = task.clone();
        t3.ideal = "FINAL=0".to_string();
        if t3.ideal == task.ideal {
            t3.ideal = "FINAL=1".to_string();
        }
        assert!(!verify_certificate(FIXTURE_KEY, &t3));
        let mut t4 = task.clone();
        t4.prompt.push('\n');
        assert!(!verify_certificate(FIXTURE_KEY, &t4));
        let mut t5 = task.clone();
        t5.certificate = t5.certificate.replace("MAC=", "MAC=0");
        assert!(!verify_certificate(FIXTURE_KEY, &t5));
        assert!(!verify_certificate(FIXTURE_KEY ^ 1, &task));
        assert!(!verify_certificate(0, &task));
    }

    #[test]
    fn scorer_exact_and_duplicates_rejected() {
        let tasks = issue_locked_batch(FIXTURE_KEY);
        let answers: Vec<String> = tasks.iter().map(|t| t.ideal.clone()).collect();
        let report = score_batch(FIXTURE_KEY, &tasks, &answers);
        assert_eq!(report.scored, 120);
        assert_eq!(report.correct, 120);
        // Trailing newline / space / extra text are wrong.
        for suffix in ["\n", "\n\n", " ", "\r\n", " extra"] {
            let mut ans = answers.clone();
            ans[0] = format!("{}{}", tasks[0].ideal, suffix);
            let r = score_batch(FIXTURE_KEY, &tasks, &ans);
            assert_eq!(r.correct, 119, "suffix {suffix:?}");
        }
        // Duplicate task id not scored twice.
        let dup_tasks = vec![tasks[0].clone(), tasks[0].clone()];
        let dup_ans = vec![tasks[0].ideal.clone(), tasks[0].ideal.clone()];
        let r = score_batch(FIXTURE_KEY, &dup_tasks, &dup_ans);
        assert_eq!(r.scored, 1);
        assert_eq!(r.duplicate_ids, 1);
        assert_eq!(r.correct, 1);
    }

    #[test]
    fn wrong_stage_value_collapses_chain() {
        // Ablation sanity (not the locked bar measurement): replacing
        // any one stage value by a fixed guess and continuing honestly
        // almost never reaches the ideal at size L.
        let mut successes = [0usize; 7];
        let mut total = 0usize;
        for seed in 7100..7140 {
            let task = issue_task(FIXTURE_KEY, 2, seed).expect("task");
            let stages = parse_prompt(&task.prompt).expect("parse");
            total += 1;
            for ablate in 0..7 {
                let mut vprev = 0i64;
                let mut ok = true;
                for (idx, st) in stages.iter().enumerate() {
                    if idx == ablate {
                        vprev = 0;
                        continue;
                    }
                    let k = modu(st.a * vprev + st.b, st.p);
                    let plain = decode_stage(&st.data, st.p, k);
                    match solve_plain(&plain, st.p) {
                        Some(v) => vprev = v,
                        None => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok && format!("FINAL={vprev}") == task.ideal {
                    successes[ablate] += 1;
                }
            }
        }
        assert_eq!(total, 40);
        for (i, s) in successes.iter().enumerate() {
            assert!(*s <= 4, "ablate stage {i}: {s}/40");
        }
    }

    #[test]
    fn invalid_size_and_prompt_rejected() {
        assert!(issue_task(FIXTURE_KEY, 3, 7000).is_none());
        assert!(solve_prompt("nonsense").is_none());
        let task = issue_task(FIXTURE_KEY, 0, 7000).expect("task");
        let broken = task.prompt.replace("END STAGE 7", "END STAGE 8");
        assert!(solve_prompt(&broken).is_none());
    }
}
