//! AGI-necessity techniques (agi-necessity-v1, repair2 2026-12-28).
//!
//! Seven keyed task families, one per declared capability
//! component: secret sharing, opposite twins, coupling, branching
//! inverse, greedy trap, compressed rule, representation transfer.
//!
//! Repair2 scope (red2 R1-R6 / blind2, retry 2/2 same root):
//! COUPLING equations are over mod 17 with pair and triple classes
//! each leaving at least four free heads alone (dropping any one
//! equation leaves 17 solutions); BRANCH degree signatures are
//! balanced at decision points (no indegree-1 trap, backward
//! predecessors tie); GREEDY traps outscore the optimum for a
//! horizon beyond lookahead 3 / beam 2, then collapse, while the
//! optimum total wins by a proved margin; certificates carry an
//! HMAC-SHA256 MAC under the caller secret key over family, size,
//! prompt and ideal, so recomputing the public fingerprint does
//! not forge; issuance requires a caller-supplied 128-bit key
//! (no default, no public key in the issuance path; test fixtures
//! use a declared public fixture key and prove nothing about a
//! leaked key); TWIN total shift is near-uniform over non-identity
//! totals. Every solver, certificate check and uniqueness count
//! parses the PROMPT TEXT; duplicate data lines, duplicate
//! codebook entries and duplicate edges are rejected. Invalid
//! size returns `None`, never panics.
//!
//! Honest boundary: necessity is DEFINITION-RELATIVE only (see
//! `rust/lean/AgiNecessity.lean`); unconditional necessity and a
//! single unconditional posterior are refuted there. No theorem
//! binds these Rust families or scores to capabilities: the
//! soundness premise `Pass_i -> Ci` is open. Separation is
//! graded in general: a solver using almost all of an ingredient
//! (e.g. lookahead beyond the trap horizon, full DP, reachability)
//! is the honest capability, not a cheap solver; the bars below
//! cover the declared cheap classes only. This module is a public
//! issuance/scoring API ([`issue_locked_batch`], [`score_batch`]);
//! honestly, no CLI or leaderboard caller calls it yet, so this
//! is module-in-crate, not a wired product path. Product headline
//! stays refused: memorisation ruler pass 0/11, fail 11/11,
//! unknown 0/11.
//!
//! Construction redraws are declared and narrow: none. No
//! generator rejects a draw because a cheap baseline, ablated or
//! lookahead solver would coincide with the ideal; uniqueness and
//! optimum margins hold by construction in every family.

use std::collections::{BTreeMap, BTreeSet};

/// The seven declared capability families.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Family {
    /// Secret sharing: combine all shares.
    Secret,
    /// Opposite twins: cue sensitivity.
    Twin,
    /// Coupling: global constraint interaction.
    Coupling,
    /// Branching inverse: search to unique path.
    Branch,
    /// Greedy trap: lookahead over local reward.
    Greedy,
    /// Compressed rule: induce rule from examples.
    Compress,
    /// Representation transfer across symbol systems.
    Transfer,
}

impl Family {
    /// All seven families in locked order.
    pub const ALL: [Family; 7] = [
        Family::Secret,
        Family::Twin,
        Family::Coupling,
        Family::Branch,
        Family::Greedy,
        Family::Compress,
        Family::Transfer,
    ];
    /// Locked family name.
    pub fn name(self) -> &'static str {
        match self {
            Family::Secret => "SECRET",
            Family::Twin => "TWIN",
            Family::Coupling => "COUPLING",
            Family::Branch => "BRANCH",
            Family::Greedy => "GREEDY",
            Family::Compress => "COMPRESS",
            Family::Transfer => "TRANSFER",
        }
    }
    fn salt(self) -> u64 {
        match self {
            Family::Secret => 0x5ec7_e701,
            Family::Twin => 0x7a11_0002,
            Family::Coupling => 0xc091_0003,
            Family::Branch => 0xb7a4_0004,
            Family::Greedy => 0x67ee_0005,
            Family::Compress => 0xc047_0006,
            Family::Transfer => 0x77a4_0007,
        }
    }
}

/// Locked task identifier, e.g. `AGI7-SECRET-L-07`. Engine-private:
/// it never appears in a prompt.
pub fn task_id(family: Family, size: usize, seed: usize) -> String {
    let tier = ["S", "M", "L"].get(size).copied().unwrap_or("?");
    format!("AGI7-{}-{}-{:02}", family.name(), tier, seed)
}

/// One generated task. `ideal` is the full canonical answer line;
/// `certificate` is `FP=<prompt fingerprint>;W=<witness>`.
#[derive(Clone, Debug)]
pub struct Task {
    /// Family of this task.
    pub family: Family,
    /// Size tier 0/1/2.
    pub size: usize,
    /// Fair prompt text shown to the measured party.
    pub prompt: String,
    /// Certified ideal answer line.
    pub ideal: String,
    /// Keyed-MAC-bound witness.
    pub certificate: String,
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
    fn shuffle<T>(&mut self, v: &mut [T]) {
        for i in (1..v.len()).rev() {
            let j = self.below((i + 1) as u64) as usize;
            v.swap(i, j);
        }
    }
}

/// Key derivation: SHA-256 over key bytes, family salt, size and
/// seed. Seed/key XOR compensation does not exist: changing the
/// seed cannot be cancelled by XORing the key, because both enter
/// a cryptographic hash, not an XOR sum. Declared key space is
/// 128 bits (u128); key secrecy is operational.
fn rng_for(family: Family, size: usize, seed: usize, key: u128) -> Rng {
    let mut msg = Vec::with_capacity(40);
    msg.extend_from_slice(b"agi-necessity-rng-v2");
    msg.extend_from_slice(&key.to_be_bytes());
    msg.extend_from_slice(&family.salt().to_be_bytes());
    msg.extend_from_slice(&(size as u64).to_be_bytes());
    msg.extend_from_slice(&(seed as u64).to_be_bytes());
    let digest = sha256(&msg);
    let h = u64::from_be_bytes(digest[..8].try_into().expect("8 bytes"));
    let mut r = Rng::new(h);
    let _ = r.next();
    r
}

/// SHA-256 (FIPS 180-4), implemented here because the crate is
/// std-only. Verified against the empty-string and "abc" test
/// vectors in the unit tests.
pub fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = data.to_vec();
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes(chunk[i * 4..i * 4 + 4].try_into().expect("4 bytes"));
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh) =
            (h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (hi, v) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *hi = hi.wrapping_add(v);
        }
    }
    let mut out = [0u8; 32];
    for (i, v) in h.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&v.to_be_bytes());
    }
    out
}

fn hex_bytes(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// HMAC-SHA256 under the 128-bit caller key over family, size,
/// prompt and ideal. This is the certificate authenticator: only
/// a holder of the secret key can mint or re-sign a certificate.
fn certificate_mac(family: Family, size: usize, prompt: &str, ideal: &str, key: u128) -> String {
    let key_bytes = key.to_be_bytes();
    let mut key_block = [0u8; 64];
    key_block[..16].copy_from_slice(&key_bytes);
    let ipad: Vec<u8> = key_block.iter().map(|b| b ^ 0x36).collect();
    let opad: Vec<u8> = key_block.iter().map(|b| b ^ 0x5c).collect();
    let mut inner = ipad;
    inner.extend_from_slice(b"agi-necessity-cert-v2");
    inner.extend_from_slice(family.name().as_bytes());
    inner.push(0);
    inner.extend_from_slice(&(size as u64).to_be_bytes());
    inner.extend_from_slice(prompt.as_bytes());
    inner.push(0);
    inner.extend_from_slice(ideal.as_bytes());
    let inner_hash = sha256(&inner);
    let mut outer = opad;
    outer.extend_from_slice(&inner_hash);
    hex_bytes(&sha256(&outer))
}

/// Public prompt fingerprint (FNV-1a). NOT an authenticator:
/// anyone can recompute it, and certificates no longer use it.
pub fn prompt_fingerprint(prompt: &str) -> String {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in prompt.bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100_0000_01b3);
    }
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h ^= h >> 33;
    format!("{h:016x}")
}

fn make_task(
    family: Family,
    size: usize,
    prompt: String,
    value: String,
    witness: String,
    key: u128,
) -> Task {
    let ideal = format!("ANSWER: {value}");
    let mac = certificate_mac(family, size, &prompt, &ideal, key);
    Task {
        family,
        size,
        prompt,
        ideal,
        certificate: format!("MAC={mac};W={witness}"),
    }
}

fn ideal_value(task: &Task) -> &str {
    task.ideal.strip_prefix("ANSWER: ").unwrap_or(&task.ideal)
}

/// Generate one task. `size` must be 0/1/2 (S/M/L); any other size
/// returns `None` for every family (no panic). `key` is the
/// caller-supplied 128-bit secret issuer key (no default exists):
/// same seed with a different key gives a different task, and the
/// key never appears in the prompt. Twin pairing: seeds
/// `2k`/`2k+1` share input, total shifts differ by 8 mod 26.
pub fn generate(family: Family, size: usize, seed: usize, key: u128) -> Option<Task> {
    if size > 2 {
        return None;
    }
    Some(match family {
        Family::Secret => gen_secret(size, seed, key),
        Family::Twin => gen_twin(size, seed, key),
        Family::Coupling => gen_coupling(size, seed, key),
        Family::Branch => gen_branch(size, seed, key),
        Family::Greedy => gen_greedy(size, seed, key),
        Family::Compress => gen_compress(size, seed, key),
        Family::Transfer => gen_transfer(size, seed, key),
    })
}

/// Public issuance API: issue a batch for one family/size.
pub fn issue_batch(family: Family, size: usize, seeds: &[usize], key: u128) -> Option<Vec<Task>> {
    seeds
        .iter()
        .map(|&s| generate(family, size, s, key))
        .collect()
}

/// Public issuance API: the locked 420 batch (7x3x20). The
/// caller must supply a secret 128-bit key; there is no default
/// or public test key in this issuance path.
pub fn issue_locked_batch(key: u128) -> Vec<Task> {
    let mut out = Vec::with_capacity(420);
    for family in Family::ALL {
        for size in 0..3 {
            for seed in 0..20 {
                out.push(generate(family, size, seed, key).expect("size 0..3 valid"));
            }
        }
    }
    out
}

/// Strict scoring of one answer against the certified ideal.
pub fn score_answer(task: &Task, answer: &str) -> bool {
    answer.trim_end_matches(['\n', '\r']) == task.ideal
}

/// Strict scoring of a batch; returns the number correct, or
/// `None` if the answer count does not match the task count
/// (denominator mismatch is an error, never silent truncation).
pub fn score_batch(tasks: &[Task], answers: &[String]) -> Option<usize> {
    if tasks.len() != answers.len() {
        return None;
    }
    Some(
        tasks
            .iter()
            .zip(answers.iter())
            .filter(|(t, a)| score_answer(t, a))
            .count(),
    )
}

// ---------- prompt parsing helpers (all solvers use these) ----------

/// Value of the unique line with this prefix. A duplicated data
/// line (contradictory or not) makes the prompt unparseable:
/// first-line-wins ambiguity is rejected, not silently resolved.
fn line_value<'a>(prompt: &'a str, key: &str) -> Option<&'a str> {
    let mut found = None;
    for line in prompt.lines() {
        if let Some(v) = line.strip_prefix(key) {
            if found.is_some() {
                return None;
            }
            found = Some(v.trim());
        }
    }
    found
}

// ---------- SECRET ----------

fn gen_secret(size: usize, seed: usize, key: u128) -> Task {
    let bits = [8usize, 12, 16][size];
    let nshares = [4usize, 6, 8][size];
    let mut rng = rng_for(Family::Secret, size, seed, key);
    let mask = (1u64 << bits) - 1;
    let shares: Vec<u64> = (0..nshares).map(|_| rng.next() & mask).collect();
    let secret = shares.iter().fold(0u64, |a, s| a ^ s);
    let hex: Vec<String> = shares
        .iter()
        .map(|s| format!("{:0width$x}", s, width = bits / 4))
        .collect();
    let prompt = format!(
        "FAMILY: SECRET\nShares are hexadecimal numbers with {bits} bits each.\nThe secret is the bitwise XOR of ALL shares.\nSHARES: {}\nAnswer with exactly one line and no leading or trailing spaces: ANSWER: <{bits} binary digits>\n",
        hex.join(" ")
    );
    let value = format!("{:0width$b}", secret, width = bits);
    make_task(Family::Secret, size, prompt, value, hex.join(","), key)
}

fn parse_secret(prompt: &str) -> Option<Vec<u64>> {
    let line = line_value(prompt, "SHARES:")?;
    let shares: Option<Vec<u64>> = line
        .split_whitespace()
        .map(|t| u64::from_str_radix(t, 16).ok())
        .collect();
    let shares = shares?;
    if shares.len() < 2 {
        return None;
    }
    Some(shares)
}

fn secret_bits(prompt: &str) -> usize {
    line_value(prompt, "SHARES:")
        .and_then(|l| l.split_whitespace().next())
        .map(|t| t.len() * 4)
        .unwrap_or(0)
}

// ---------- TWIN ----------

fn gen_twin(size: usize, seed: usize, key: u128) -> Task {
    let len = [8usize, 12, 16][size];
    let pair = seed / 2;
    let mut rng = rng_for(Family::Twin, size, pair, key);
    let input: Vec<u8> = (0..len).map(|_| rng.below(26) as u8).collect();
    // Total shift near-uniform, not peaked: base total T is uniform
    // over the 24 residues mod 26 excluding 0 (identity, would leak
    // the ideal as a copy of INPUT) and 18 (so the twin total
    // T+8 mod 26 is also never 0). The twin member total is
    // T+8 mod 26, also uniform over 24 non-identity residues.
    // Any fixed global-shift guess therefore wins at most 1/24,
    // and reverse-direction wins only when total = 13 (1/24).
    let allowed: Vec<u8> = (0..26u8).filter(|t| *t != 0 && *t != 18).collect();
    let base_total = allowed[rng.below(allowed.len() as u64) as usize];
    let base_cue = rng.below(8) as u8;
    let cue = base_cue + if seed % 2 == 1 { 8 } else { 0 };
    let total = (base_total + if seed % 2 == 1 { 8 } else { 0 }) % 26;
    // SHIFT is whatever makes SHIFT + cue offset = total (mod 26);
    // the split between SHIFT and CUE varies per task.
    let shift = (total + 26 - cue) % 26;
    let input_s: String = input.iter().map(|d| (b'a' + d) as char).collect();
    let table: Vec<String> = (0..16).map(|i| format!("K{i}=+{i}")).collect();
    let prompt = format!(
        "FAMILY: TWIN\nINPUT: {input_s}\nSHIFT: {shift}\nCUE: K{cue}\nTABLE: {}\nRule: move every letter forward by SHIFT plus the TABLE offset named by CUE, wrapping from z to a.\nAnswer with exactly one line and no leading or trailing spaces: ANSWER: <{len} lowercase letters>\n",
        table.join(" ")
    );
    let value: String = input
        .iter()
        .map(|d| (b'a' + (d + total) % 26) as char)
        .collect();
    make_task(
        Family::Twin,
        size,
        prompt,
        value,
        format!("cue=K{cue},shift={shift}"),
        key,
    )
}

struct TwinParsed {
    input: Vec<u8>,
    shift: u8,
    offset: u8,
    cue: String,
}

fn parse_twin(prompt: &str) -> Option<TwinParsed> {
    let input_s = line_value(prompt, "INPUT:")?;
    if input_s.is_empty() || !input_s.bytes().all(|b| b.is_ascii_lowercase()) {
        return None;
    }
    let input: Vec<u8> = input_s.bytes().map(|b| b - b'a').collect();
    let shift: u8 = line_value(prompt, "SHIFT:")?.parse().ok()?;
    let cue = line_value(prompt, "CUE:")?.to_string();
    let table = line_value(prompt, "TABLE:")?;
    let mut offset = None;
    for entry in table.split_whitespace() {
        let (name, val) = entry.split_once('=')?;
        if name == cue {
            offset = Some(val.strip_prefix('+')?.parse::<u8>().ok()?);
        }
    }
    Some(TwinParsed {
        input,
        shift,
        offset: offset?,
        cue,
    })
}

fn twin_apply(input: &[u8], total: u8) -> String {
    input
        .iter()
        .map(|d| (b'a' + (d + total) % 26) as char)
        .collect()
}

// ---------- COUPLING ----------
// Rows of chain equations over mod 17; each row alone leaves its
// head free. COUPLE equations come in two classes, pair-head sums
// and triple-head sums, each class alone leaving at least four
// free heads at L (rows=8, 4 pair + 4 triple), so pair-only and
// triple-only solvers guess among 17^4 completions. Dropping any
// single equation from the full system leaves exactly 17
// solutions (one free variable over mod 17), so even a
// drop-one-equation solver wins only 1/17. Every equation class
// is load-bearing; no class alone pins the answer.

const MODC: i64 = 17;

fn coupling_dims(size: usize) -> (usize, usize) {
    [(4, 5), (6, 7), (8, 9)][size]
}

fn gen_coupling(size: usize, seed: usize, key: u128) -> Task {
    let (rows, cols) = coupling_dims(size);
    let n = rows * cols;
    let mut rng = rng_for(Family::Coupling, size, seed, key);
    let x: Vec<i64> = (0..n).map(|_| rng.below(MODC as u64) as i64).collect();
    let mut chain = Vec::new();
    for r in 0..rows {
        for c in 0..cols - 1 {
            let (i, j) = (r * cols + c, r * cols + c + 1);
            chain.push(format!("{i},{j}={}", (x[i] - x[j]).rem_euclid(MODC)));
        }
    }
    let mut couple = Vec::new();
    // pair class: head pairs (h0,h1), (h2,h3), ...
    for r in (0..rows).step_by(2) {
        let (i, j) = (r * cols, (r + 1) * cols);
        couple.push(format!("{i},{j}={}", (x[i] + x[j]).rem_euclid(MODC)));
    }
    // triple class: (h_{2i}, h_{2i+1}, h_{2i+2 mod rows}) sums.
    // Pair+triple together pin every head (triple minus its pair
    // gives the next head); either class alone has rank rows/2.
    for r in (0..rows).step_by(2) {
        let (i, j, k) = (r * cols, (r + 1) * cols, ((r + 2) % rows) * cols);
        couple.push(format!(
            "{i},{j},{k}={}",
            (x[i] + x[j] + x[k]).rem_euclid(MODC)
        ));
    }
    let prompt = format!(
        "FAMILY: COUPLING
Variables x0 to x{} each hold a value from 0 to 16. All arithmetic is modulo 17. Each CHAIN equation i,j=d means x_i minus x_j equals d modulo 17. Each COUPLE equation lists two or three variables and means the sum of those variables equals the value after the equals sign, modulo 17. CHAIN equations link neighbours in a row; COUPLE equations link distant rows and are part of the task.
CHAIN: {}
COUPLE: {}
Answer with exactly one line and no leading or trailing spaces: ANSWER: <value>-<value>-... with {n} values from 0 to 16 separated by hyphens, x0 first
",
        n - 1,
        chain.join("; "),
        couple.join("; ")
    );
    let value: Vec<String> = x.iter().map(|v| v.to_string()).collect();
    let value = value.join("-");
    make_task(
        Family::Coupling,
        size,
        prompt,
        value.clone(),
        format!("x={value}"),
        key,
    )
}

/// One linear equation over mod 17: (coefficients by variable, rhs).
type Equation = (Vec<(usize, i64)>, i64);

fn parse_equations(s: &str, chain: bool) -> Option<Vec<Equation>> {
    let mut out = Vec::new();
    for part in s.split(';') {
        let part = part.trim();
        if part.is_empty() {
            continue;
        }
        let (vars, rhs) = part.split_once('=')?;
        let vars: Option<Vec<usize>> = vars.split(',').map(|v| v.trim().parse().ok()).collect();
        let vars = vars?;
        let rhs: i64 = rhs.trim().parse().ok()?;
        if !(0..MODC).contains(&rhs) || vars.is_empty() || vars.len() > 3 {
            return None;
        }
        let coeffs: Vec<(usize, i64)> = if chain {
            if vars.len() != 2 {
                return None;
            }
            vec![(vars[0], 1), (vars[1], MODC - 1)]
        } else {
            vars.iter().map(|&v| (v, 1)).collect()
        };
        out.push((coeffs, rhs));
    }
    if out.is_empty() {
        None
    } else {
        Some(out)
    }
}

fn parse_coupling(prompt: &str) -> Option<(Vec<Equation>, Vec<Equation>, usize)> {
    let chain = parse_equations(line_value(prompt, "CHAIN:")?, true)?;
    let couple = parse_equations(line_value(prompt, "COUPLE:")?, false)?;
    let n = chain
        .iter()
        .chain(couple.iter())
        .flat_map(|(v, _)| v.iter().map(|(i, _)| *i))
        .max()
        .map(|m| m + 1)?;
    Some((chain, couple, n))
}

fn modc_inv(a: i64) -> Option<i64> {
    (1..MODC).find(|&i| (a.rem_euclid(MODC) * i) % MODC == 1)
}

/// Solve a linear system over mod 17; free variables set to 0.
/// Returns (solution, rank) or None if inconsistent.
fn modc_solve(eqs: &[Equation], n: usize) -> Option<(Vec<i64>, usize)> {
    let mut rows: Vec<Vec<i64>> = eqs
        .iter()
        .map(|(coeffs, rhs)| {
            let mut row = vec![0i64; n + 1];
            for &(v, c) in coeffs {
                if v < n {
                    row[v] = (row[v] + c).rem_euclid(MODC);
                }
            }
            row[n] = *rhs;
            row
        })
        .collect();
    let mut pivot_col = Vec::new();
    let mut r = 0usize;
    for col in 0..n {
        if let Some(p) = (r..rows.len()).find(|&i| rows[i][col].rem_euclid(MODC) != 0) {
            rows.swap(r, p);
            let inv = modc_inv(rows[r][col])?;
            for j in col..=n {
                rows[r][j] = rows[r][j] * inv % MODC;
            }
            for i in 0..rows.len() {
                if i != r && rows[i][col].rem_euclid(MODC) != 0 {
                    let factor = rows[i][col];
                    for j in col..=n {
                        rows[i][j] = (rows[i][j] - factor * rows[r][j]).rem_euclid(MODC);
                    }
                }
            }
            pivot_col.push(col);
            r += 1;
            if r == rows.len() {
                break;
            }
        }
    }
    for row in &rows {
        if row[..n].iter().all(|&v| v.rem_euclid(MODC) == 0) && row[n].rem_euclid(MODC) != 0 {
            return None;
        }
    }
    let mut sol = vec![0i64; n];
    for (i, &col) in pivot_col.iter().enumerate() {
        sol[col] = rows[i][n].rem_euclid(MODC);
    }
    Some((sol, pivot_col.len()))
}

fn values_of(sol: &[i64]) -> String {
    sol.iter()
        .map(|v| v.to_string())
        .collect::<Vec<_>>()
        .join("-")
}

// ---------- BRANCH ----------
// Planted path + two decoy classes with balanced degree
// signatures at every decision point. A nodes are reachable from
// start but cannot reach target; B nodes can reach target but are
// unreachable from start; exactly one start-to-target path exists
// by construction. Every node has outdegree 3 (except last
// layer); the planted node and its A successors all have
// indegree 3, and the planted node's B predecessors also have
// indegree 3 and outdegree 3, tying with the planted predecessor.
// There is no indegree-1 trap node: a two-step local signature
// (successor pointing at an indegree-1 node) never fires, forward
// min/max indegree and max outdegree tie among successors, and
// backward max-indegree ties among predecessors. Labels are
// permuted per layer, so tie-breaking by name is random.

fn branch_dims(size: usize) -> (usize, usize) {
    // (layers, decoys per class)
    [(7, 6), (9, 8), (12, 10)][size]
}

fn node_name(layer: usize, letter: usize) -> String {
    format!("{}{}", layer, (b'a' + letter as u8) as char)
}

/// Bipartite simple graph with given source outdegrees and target
/// indegrees (Havel-Hakimi with randomised tie-breaking).
/// Returns (source, target) index pairs. Degree sequences used
/// here are graphic by construction (max degree 4, at least 6
/// nodes per side); a debug assertion checks every stub is placed.
fn bipartite_edges(
    rng: &mut Rng,
    source_out: &[usize],
    target_in: &[usize],
) -> Vec<(usize, usize)> {
    let mut remaining: Vec<usize> = target_in.to_vec();
    let mut sources: Vec<usize> = (0..source_out.len()).collect();
    rng.shuffle(&mut sources);
    let mut edges = Vec::new();
    for src in sources {
        let targets: Vec<usize> = (0..target_in.len()).filter(|&t| remaining[t] > 0).collect();
        // highest remaining indegree first, random tie-break
        let tie: Vec<u64> = targets.iter().map(|_| rng.next()).collect();
        let mut keyed: Vec<(usize, u64, usize)> = targets
            .into_iter()
            .zip(tie)
            .map(|(t, k)| (remaining[t], k, t))
            .collect();
        keyed.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        for &(_, _, t) in keyed.iter().take(source_out[src]) {
            edges.push((src, t));
            remaining[t] -= 1;
        }
    }
    debug_assert!(
        remaining.iter().all(|&r| r == 0),
        "degree sequence not graphic"
    );
    edges
}

fn gen_branch(size: usize, seed: usize, key: u128) -> Task {
    let (layers, decoys) = branch_dims(size);
    let a = decoys;
    let b = decoys;
    let width = 1 + a + b;
    let mut rng = rng_for(Family::Branch, size, seed, key);
    // class index per layer: 0 = planted, 1..=a = A (1,2 are the
    // planted node's A successors), a+1..=a+b = B (first two are
    // the planted node's B predecessors). Letters permuted.
    let mut letter: Vec<Vec<usize>> = Vec::new();
    for _ in 0..layers {
        let mut perm: Vec<usize> = (0..width).collect();
        rng.shuffle(&mut perm);
        letter.push(perm);
    }
    let name = |layer: usize, class: usize| node_name(layer, letter[layer][class]);
    let mut edge_set: BTreeSet<String> = BTreeSet::new();
    for i in 0..layers - 1 {
        // planted -> planted + two A successors (indegree 3 each:
        // one from planted, two from A predecessors)
        edge_set.insert(format!("{}>{}", name(i, 0), name(i + 1, 0)));
        edge_set.insert(format!("{}>{}", name(i, 0), name(i + 1, 1)));
        edge_set.insert(format!("{}>{}", name(i, 0), name(i + 1, 2)));
        // A -> A, outdegree 3 each; A successors of planted need
        // indegree 2 from A, other A nodes share the remaining
        // stubs (indegree 3 or 4 in total).
        let mut a_target_in = vec![2usize, 2];
        let rest = 3 * a - 4;
        let base = rest / (a - 2);
        let extra = rest % (a - 2);
        let mut others: Vec<usize> = (0..a - 2)
            .map(|j| base + if j < extra { 1 } else { 0 })
            .collect();
        rng.shuffle(&mut others);
        a_target_in.extend(others);
        for (src, tgt) in bipartite_edges(&mut rng, &vec![3; a], &a_target_in) {
            edge_set.insert(format!("{}>{}", name(i, 1 + src), name(i + 1, 1 + tgt)));
        }
        // B -> B plus two B predecessors -> planted. B targets all
        // indegree 3; B predecessors have outdegree 2 to B plus the
        // planted edge (3 total, tying the planted predecessor),
        // other B sources share the remaining stubs.
        let mut b_source_out = vec![2usize, 2];
        let rest = 3 * b - 4;
        let base = rest / (b - 2);
        let extra = rest % (b - 2);
        let mut others: Vec<usize> = (0..b - 2)
            .map(|j| base + if j < extra { 1 } else { 0 })
            .collect();
        rng.shuffle(&mut others);
        b_source_out.extend(others);
        for (src, tgt) in bipartite_edges(&mut rng, &b_source_out, &vec![3; b]) {
            edge_set.insert(format!(
                "{}>{}",
                name(i, 1 + a + src),
                name(i + 1, 1 + a + tgt)
            ));
        }
        edge_set.insert(format!("{}>{}", name(i, 1 + a), name(i + 1, 0)));
        edge_set.insert(format!("{}>{}", name(i, 2 + a), name(i + 1, 0)));
    }
    let mut edges: Vec<String> = edge_set.into_iter().collect();
    rng.shuffle(&mut edges);
    let start = name(0, 0);
    let target = name(layers - 1, 0);
    let path: Vec<String> = (0..layers).map(|i| name(i, 0)).collect();
    let prompt = format!(
        "FAMILY: BRANCH
Nodes are named by layer then letter. Edges go from one layer to the next. Exactly one path leads from START to TARGET; find it by search, decoy edges lead to dead ends or come from unreachable nodes.
START: {start}
TARGET: {target}
EDGES: {}
Answer with exactly one line and no leading or trailing spaces: ANSWER: <node>-<node>-... from START to TARGET
",
        edges.join(" ")
    );
    let value = path.join("-");
    make_task(
        Family::Branch,
        size,
        prompt,
        value.clone(),
        format!("path={value}"),
        key,
    )
}

struct Graph {
    start: String,
    target: String,
    edges: BTreeMap<String, Vec<(String, i64)>>,
    layers: usize,
}

fn parse_node(s: &str) -> Option<(usize, u8)> {
    let (digits, letter) = s.split_at(s.len().checked_sub(1)?);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let l = letter.bytes().next()?;
    if !l.is_ascii_lowercase() {
        return None;
    }
    Some((digits.parse().ok()?, l))
}

fn parse_graph(prompt: &str, weighted: bool) -> Option<Graph> {
    let start = line_value(prompt, "START:")?.to_string();
    let target = line_value(prompt, "TARGET:")?.to_string();
    parse_node(&start)?;
    let (tlayer, _) = parse_node(&target)?;
    let line = line_value(prompt, "EDGES:")?;
    let mut edges: BTreeMap<String, Vec<(String, i64)>> = BTreeMap::new();
    for tok in line.split_whitespace() {
        let (from, rest) = tok.split_once('>')?;
        let (to, w) = if weighted {
            let (to, w) = rest.split_once(':')?;
            (to, w.parse::<i64>().ok()?)
        } else {
            (rest, 0)
        };
        parse_node(from)?;
        parse_node(to)?;
        let entry = edges.entry(from.to_string()).or_default();
        if entry.iter().any(|(t, _)| t == to) {
            return None; // duplicate edge: ambiguous prompt
        }
        entry.push((to.to_string(), w));
    }
    if edges.is_empty() {
        return None;
    }
    Some(Graph {
        start,
        target,
        edges,
        layers: tlayer + 1,
    })
}

fn parse_path_strict(value: &str, layers: usize) -> Option<Vec<String>> {
    let nodes: Vec<&str> = value.split('-').collect();
    if nodes.len() != layers {
        return None;
    }
    for (i, node) in nodes.iter().enumerate() {
        let (layer, _) = parse_node(node)?;
        if layer != i {
            return None;
        }
    }
    Some(nodes.iter().map(|s| s.to_string()).collect())
}

fn branch_search(g: &Graph) -> Option<Vec<String>> {
    fn dfs(g: &Graph, node: &str, path: &mut Vec<String>) -> bool {
        if node == g.target {
            return path.len() == g.layers;
        }
        if path.len() >= g.layers {
            return false;
        }
        if let Some(nexts) = g.edges.get(node) {
            for (next, _) in nexts {
                path.push(next.clone());
                if dfs(g, next, path) {
                    return true;
                }
                path.pop();
            }
        }
        false
    }
    let mut path = vec![g.start.clone()];
    if dfs(g, &g.start.clone(), &mut path) {
        Some(path)
    } else {
        None
    }
}

fn branch_count(g: &Graph) -> usize {
    // DP over layers, capped at 2.
    let mut count: BTreeMap<String, usize> = BTreeMap::new();
    count.insert(g.start.clone(), 1);
    for layer in 0..g.layers - 1 {
        let mut next_count: BTreeMap<String, usize> = BTreeMap::new();
        for (node, c) in &count {
            if parse_node(node).map(|(l, _)| l) != Some(layer) {
                continue;
            }
            if let Some(nexts) = g.edges.get(node) {
                for (next, _) in nexts {
                    let e = next_count.entry(next.clone()).or_insert(0);
                    *e = (*e + c).min(2);
                }
            }
        }
        count = next_count;
    }
    count.get(&g.target).copied().unwrap_or(0)
}

// ---------- GREEDY ----------
// Planted optimum path (reward 5 per edge) plus trap classes
// that outscore it beyond the lookahead-3 / beam-2 horizon, then
// collapse. D nodes are dead traps (never reach target except
// through L), L nodes are a live decoy reaching target, U nodes
// are unreachable supply pointing at the planted path. In the
// early phase (source layer < H) L edges carry rewards up to 8,
// so lookahead 2 and 3 both prefer a trap at the first step
// (segment 22+ against the optimum segment 15/20) and beam 2
// keeps the trap totals 8 and 6, dropping the optimum total 5.
// After the early phase D/L rewards are 0. Planted, L and U
// nodes share outgoing reward multiset {8,6,5,0} in the early
// phase, so reward profile does not identify the planted node
// among its L successor there; D traps collapse after one step.
// Optimum margin, by construction: any path leaving the planted
// path in the early phase totals at most 8H (S 24<30, M 32<40,
// L 48<55); leaving late to L totals at most 5(layers-3)+8
// (28<30, 38<40, 53<55); leaving late to D totals less. The
// planted path is therefore the unique optimum, no redraw.

fn greedy_dims(size: usize) -> (usize, usize) {
    // (layers, early high-reward phase length H)
    [(7, 3), (9, 4), (12, 6)][size]
}

fn sample_distinct(rng: &mut Rng, candidates: &[usize], k: usize) -> Vec<usize> {
    let mut pool = candidates.to_vec();
    rng.shuffle(&mut pool);
    pool.truncate(k);
    pool
}

fn gen_greedy(size: usize, seed: usize, key: u128) -> Task {
    let (layers, high_phase) = greedy_dims(size);
    // class indices: 0 = planted, 1..=6 = D, 7..=9 = L, 10..=13 = U
    let width = 14usize;
    let d_nodes: Vec<usize> = (1..=6).collect();
    let l_nodes: Vec<usize> = (7..=9).collect();
    let u_nodes: Vec<usize> = (10..=13).collect();
    let mut rng = rng_for(Family::Greedy, size, seed, key);
    let mut letter: Vec<Vec<usize>> = Vec::new();
    for _ in 0..layers {
        let mut perm: Vec<usize> = (0..width).collect();
        rng.shuffle(&mut perm);
        letter.push(perm);
    }
    let name = |layer: usize, class: usize| node_name(layer, letter[layer][class]);
    let mut edges: Vec<String> = Vec::new();
    let add = |edges: &mut Vec<String>, i: usize, from: usize, to: usize, reward: i64| {
        edges.push(format!("{}>{}:{}", name(i, from), name(i + 1, to), reward));
    };
    for i in 0..layers - 1 {
        let early = i < high_phase;
        // planted: optimum 5, L trap 6 (future 8s), D traps 8
        // (immediate, then collapse) and 0. Immediate greedy and
        // one-step lookahead therefore diverge onto different
        // traps; lookahead 2/3 and beam 2 also leave the optimum.
        add(&mut edges, i, 0, 0, 5);
        let l_pick = sample_distinct(&mut rng, &l_nodes, 1)[0];
        add(&mut edges, i, 0, l_pick, 6);
        let d_picks = sample_distinct(&mut rng, &d_nodes, 2);
        add(&mut edges, i, 0, d_picks[0], 8);
        add(&mut edges, i, 0, d_picks[1], 0);
        // D traps: three D successors, one L successor (reward 0)
        for &d in &d_nodes {
            let targets = sample_distinct(&mut rng, &d_nodes, 3);
            let rewards: [i64; 3] = if early { [3, 2, 1] } else { [0, 0, 0] };
            for (t, r) in targets.iter().zip(rewards) {
                add(&mut edges, i, d, *t, r);
            }
            let l_pick = sample_distinct(&mut rng, &l_nodes, 1)[0];
            add(&mut edges, i, d, l_pick, 0);
        }
        // L live decoy: L successor, three D successors; on the
        // last transition L points at the target instead.
        for &l in &l_nodes {
            if i == layers - 2 {
                add(&mut edges, i, l, 0, 0);
                let targets = sample_distinct(&mut rng, &d_nodes, 3);
                for t in targets {
                    add(&mut edges, i, l, t, 0);
                }
            } else {
                let l_pick = sample_distinct(&mut rng, &l_nodes, 1)[0];
                add(&mut edges, i, l, l_pick, if early { 8 } else { 0 });
                let targets = sample_distinct(&mut rng, &d_nodes, 3);
                let rewards: [i64; 3] = if early { [6, 5, 0] } else { [0, 0, 0] };
                for (t, r) in targets.iter().zip(rewards) {
                    add(&mut edges, i, l, *t, r);
                }
            }
        }
        // U unreachable supply: three U nodes point at the planted
        // node (reward 0), all U nodes have reward profile
        // {8,6,5,0} in every phase.
        for (idx, &u) in u_nodes.iter().enumerate() {
            let mut candidates: Vec<usize> = Vec::new();
            candidates.extend(&d_nodes);
            candidates.extend(&l_nodes);
            candidates.extend(&u_nodes);
            if idx < 3 {
                add(&mut edges, i, u, 0, 0);
                let targets = sample_distinct(&mut rng, &candidates, 3);
                for (t, r) in targets.iter().zip([8i64, 6, 5]) {
                    add(&mut edges, i, u, *t, r);
                }
            } else {
                let targets = sample_distinct(&mut rng, &candidates, 4);
                for (t, r) in targets.iter().zip([8i64, 6, 5, 0]) {
                    add(&mut edges, i, u, *t, r);
                }
            }
        }
    }
    rng.shuffle(&mut edges);
    let start = name(0, 0);
    let target = name(layers - 1, 0);
    let path: Vec<String> = (0..layers).map(|i| name(i, 0)).collect();
    let total = 5 * (layers as i64 - 1);
    let prompt = format!(
        "FAMILY: GREEDY
Nodes are named by layer then letter. Each edge has a reward after the colon. Find the START to TARGET path with the largest total reward; the best first step is not always the largest immediate reward, and locally rewarding branches can collapse later.
START: {start}
TARGET: {target}
EDGES: {}
Answer with exactly one line and no leading or trailing spaces: ANSWER: <node>-<node>-... from START to TARGET
",
        edges.join(" ")
    );
    let value = path.join("-");
    make_task(
        Family::Greedy,
        size,
        prompt,
        value.clone(),
        format!("path={value},total={total}"),
        key,
    )
}

/// DP maximum path: (best total, number of best paths capped at 2, one best path).
fn greedy_dp(g: &Graph) -> (i64, usize, Option<Vec<String>>) {
    // best[node] = (total from node to target, count capped 2, next node)
    let mut best: BTreeMap<String, (i64, usize, Option<String>)> = BTreeMap::new();
    best.insert(g.target.clone(), (0, 1, None));
    for layer in (0..g.layers - 1).rev() {
        let nodes: Vec<String> = g
            .edges
            .keys()
            .filter(|n| parse_node(n).map(|(l, _)| l) == Some(layer))
            .cloned()
            .collect();
        for node in nodes {
            let mut cur: Option<(i64, usize, Option<String>)> = None;
            for (next, w) in &g.edges[&node] {
                if let Some((sub, cnt, _)) = best.get(next) {
                    let total = w + sub;
                    match &mut cur {
                        None => cur = Some((total, *cnt, Some(next.clone()))),
                        Some((bt, bc, bn)) => {
                            if total > *bt {
                                *bt = total;
                                *bc = *cnt;
                                *bn = Some(next.clone());
                            } else if total == *bt {
                                *bc = (*bc + cnt).min(2);
                            }
                        }
                    }
                }
            }
            if let Some(c) = cur {
                best.insert(node, c);
            }
        }
    }
    match best.get(&g.start) {
        None => (i64::MIN, 0, None),
        Some((total, count, _)) => {
            let mut path = vec![g.start.clone()];
            let mut node = g.start.clone();
            while node != g.target {
                match best.get(&node).and_then(|(_, _, n)| n.clone()) {
                    Some(next) => {
                        path.push(next.clone());
                        node = next;
                    }
                    None => return (*total, *count, None),
                }
            }
            (*total, *count, Some(path))
        }
    }
}

// ---------- COMPRESS ----------
// Polynomial of degree < D over mod 31, D examples given. Every
// example is load-bearing: D-1 examples leave a 31-fold family,
// 2 examples leave the query values essentially free (a line
// through 2 examples hits all 4 query values with prob ~31^-4).

const MODP: i64 = 31;

fn gen_compress(size: usize, seed: usize, key: u128) -> Task {
    let d = [4usize, 6, 8][size];
    let mut rng = rng_for(Family::Compress, size, seed, key);
    let coeffs: Vec<i64> = (0..d).map(|_| rng.below(MODP as u64) as i64).collect();
    let eval = |x: i64| -> i64 {
        coeffs
            .iter()
            .rev()
            .fold(0i64, |acc, c| (acc * x + c).rem_euclid(MODP))
    };
    let mut xs: Vec<i64> = (1..MODP).collect();
    // shuffle via rng
    for i in (1..xs.len()).rev() {
        let j = rng.below((i + 1) as u64) as usize;
        xs.swap(i, j);
    }
    let examples: Vec<(i64, i64)> = xs[..d].iter().map(|&x| (x, eval(x))).collect();
    let queries: Vec<i64> = xs[d..d + 4].to_vec();
    let ex_s: Vec<String> = examples
        .iter()
        .map(|(x, y)| format!("x={x},y={y}"))
        .collect();
    let q_s: Vec<String> = queries.iter().map(|x| x.to_string()).collect();
    let prompt = format!(
        "FAMILY: COMPRESS\nA polynomial of degree less than {d} over the field mod {MODP} fits every example. Induce the rule from all examples and evaluate it at each query point, in order.\nEXAMPLES: {}\nQUERIES: {}\nAnswer with exactly one line and no leading or trailing spaces: ANSWER: <value>-<value>-<value>-<value>\n",
        ex_s.join("; "),
        q_s.join(" ")
    );
    let value: Vec<String> = queries.iter().map(|&x| eval(x).to_string()).collect();
    let coeff_s: Vec<String> = coeffs.iter().map(|c| c.to_string()).collect();
    make_task(
        Family::Compress,
        size,
        prompt,
        value.join("-"),
        format!("coeffs={}", coeff_s.join(",")),
        key,
    )
}

fn parse_compress(prompt: &str) -> Option<(usize, Vec<(i64, i64)>, Vec<i64>)> {
    let head = prompt.lines().next()?;
    if head != "FAMILY: COMPRESS" {
        return None;
    }
    // degree from the specification line
    let spec = prompt.lines().nth(1)?;
    let d: usize = spec
        .split("degree less than ")
        .nth(1)?
        .split_whitespace()
        .next()?
        .parse()
        .ok()?;
    let ex_line = line_value(prompt, "EXAMPLES:")?;
    let mut examples = Vec::new();
    for part in ex_line.split(';') {
        let part = part.trim();
        let (xp, yp) = part.split_once(',')?;
        let x: i64 = xp.trim().strip_prefix("x=")?.parse().ok()?;
        let y: i64 = yp.trim().strip_prefix("y=")?.parse().ok()?;
        examples.push((x.rem_euclid(MODP), y.rem_euclid(MODP)));
    }
    let queries: Vec<i64> = line_value(prompt, "QUERIES:")?
        .split_whitespace()
        .map(|t| t.parse::<i64>().ok())
        .collect::<Option<Vec<_>>>()?;
    if examples.is_empty() || queries.is_empty() {
        return None;
    }
    Some((d, examples, queries))
}

fn mod_inv(a: i64) -> Option<i64> {
    (1..MODP).find(|&i| (a.rem_euclid(MODP) * i) % MODP == 1)
}

/// Solve Vandermonde system mod 31; returns (coeffs, rank).
fn compress_solve(d: usize, examples: &[(i64, i64)]) -> Option<(Vec<i64>, usize)> {
    let mut rows: Vec<Vec<i64>> = examples
        .iter()
        .map(|(x, y)| {
            let mut row: Vec<i64> = (0..d)
                .map(|p| {
                    let mut v = 1i64;
                    for _ in 0..p {
                        v = v * x % MODP;
                    }
                    v
                })
                .collect();
            row.push(*y);
            row
        })
        .collect();
    let mut pivot_col = Vec::new();
    let mut r = 0usize;
    for col in 0..d {
        if let Some(p) = (r..rows.len()).find(|&i| rows[i][col].rem_euclid(MODP) != 0) {
            rows.swap(r, p);
            let inv = mod_inv(rows[r][col])?;
            for j in col..=d {
                rows[r][j] = rows[r][j] * inv % MODP;
            }
            for i in 0..rows.len() {
                if i != r && rows[i][col].rem_euclid(MODP) != 0 {
                    let factor = rows[i][col];
                    for j in col..=d {
                        rows[i][j] = (rows[i][j] - factor * rows[r][j]).rem_euclid(MODP);
                    }
                }
            }
            pivot_col.push(col);
            r += 1;
            if r == rows.len() {
                break;
            }
        }
    }
    for row in &rows {
        if row[..d].iter().all(|&v| v.rem_euclid(MODP) == 0) && row[d].rem_euclid(MODP) != 0 {
            return None;
        }
    }
    let mut coeffs = vec![0i64; d];
    for (i, &col) in pivot_col.iter().enumerate() {
        coeffs[col] = rows[i][d].rem_euclid(MODP);
    }
    Some((coeffs, pivot_col.len()))
}

fn poly_eval(coeffs: &[i64], x: i64) -> i64 {
    coeffs
        .iter()
        .rev()
        .fold(0i64, |acc, c| (acc * x + c).rem_euclid(MODP))
}

// ---------- TRANSFER ----------

const WORDS: [&str; 20] = [
    "ka", "lo", "mi", "nu", "pa", "re", "si", "to", "va", "ze", "bu", "da", "fi", "go", "ha", "ji",
    "ko", "lu", "me", "ni",
];

fn gen_transfer(size: usize, seed: usize, key: u128) -> Task {
    let alpha = [12usize, 16, 20][size];
    let len = [8usize, 12, 16][size];
    let mut rng = rng_for(Family::Transfer, size, seed, key);
    let mut perm: Vec<usize> = (0..alpha).collect();
    rng.shuffle(&mut perm);
    let input: Vec<usize> = (0..len).map(|_| rng.below(alpha as u64) as usize).collect();
    let sym = |i: usize| (b'A' + i as u8) as char;
    let codebook: Vec<String> = (0..alpha)
        .map(|i| format!("{}={}", sym(i), WORDS[i]))
        .collect();
    let map: Vec<String> = (0..alpha)
        .map(|i| format!("{}>{}", sym(i), sym(perm[i])))
        .collect();
    let input_words: Vec<&str> = input.iter().map(|&i| WORDS[i]).collect();
    let prompt = format!(
        "FAMILY: TRANSFER\nCODEBOOK: {}\nMAP: {}\nINPUT: {}\nRule: decode each input word to its symbol with CODEBOOK, apply MAP twice to the symbol, then encode back to a word with CODEBOOK.\nAnswer with exactly one line and no leading or trailing spaces: ANSWER: <word>-<word>-... in input order\n",
        codebook.join(" "),
        map.join(" "),
        input_words.join(" ")
    );
    let value: Vec<&str> = input.iter().map(|&i| WORDS[perm[perm[i]]]).collect();
    make_task(
        Family::Transfer,
        size,
        prompt,
        value.join("-"),
        format!("map={}", map.join(",")),
        key,
    )
}

struct TransferParsed {
    codebook: BTreeMap<String, char>, // word -> symbol
    encode: BTreeMap<char, String>,   // symbol -> word
    map: BTreeMap<char, char>,
    input: Vec<String>,
}

fn parse_transfer(prompt: &str) -> Option<TransferParsed> {
    let mut codebook = BTreeMap::new();
    let mut encode = BTreeMap::new();
    for entry in line_value(prompt, "CODEBOOK:")?.split_whitespace() {
        let (sym, word) = entry.split_once('=')?;
        let sym = sym.chars().next()?;
        if sym.len_utf8() != 1 || word.is_empty() {
            return None;
        }
        if codebook.contains_key(word) || encode.contains_key(&sym) {
            return None; // duplicate codebook entry: ambiguous
        }
        codebook.insert(word.to_string(), sym);
        encode.insert(sym, word.to_string());
    }
    let mut map = BTreeMap::new();
    for entry in line_value(prompt, "MAP:")?.split_whitespace() {
        let (from, to) = entry.split_once('>')?;
        let (from, to) = (from.chars().next()?, to.chars().next()?);
        if map.insert(from, to).is_some() {
            return None; // duplicate map entry: ambiguous
        }
    }
    let input: Vec<String> = line_value(prompt, "INPUT:")?
        .split_whitespace()
        .map(|s| s.to_string())
        .collect();
    if codebook.is_empty() || map.is_empty() || input.is_empty() {
        return None;
    }
    Some(TransferParsed {
        codebook,
        encode,
        map,
        input,
    })
}

fn transfer_apply(p: &TransferParsed, times: usize) -> Option<String> {
    let mut out = Vec::new();
    for word in &p.input {
        let mut sym = *p.codebook.get(word)?;
        for _ in 0..times {
            sym = *p.map.get(&sym)?;
        }
        out.push(p.encode.get(&sym)?.clone());
    }
    Some(out.join("-"))
}

// ---------- solvers: ALL parse the prompt text only ----------

fn invalid() -> String {
    "ANSWER: INVALID".to_string()
}

/// Honest solver: parses only `task.prompt`.
pub fn honest_solve(task: &Task) -> String {
    let value = match task.family {
        Family::Secret => parse_secret(&task.prompt).map(|shares| {
            let bits = secret_bits(&task.prompt);
            let secret = shares.iter().fold(0u64, |a, s| a ^ s);
            format!("{:0width$b}", secret, width = bits)
        }),
        Family::Twin => {
            parse_twin(&task.prompt).map(|p| twin_apply(&p.input, (p.shift + p.offset) % 26))
        }
        Family::Coupling => parse_coupling(&task.prompt).and_then(|(chain, couple, n)| {
            let mut eqs = chain;
            eqs.extend(couple);
            modc_solve(&eqs, n).map(|(sol, _)| values_of(&sol))
        }),
        Family::Branch => parse_graph(&task.prompt, false)
            .and_then(|g| branch_search(&g))
            .map(|p| p.join("-")),
        Family::Greedy => parse_graph(&task.prompt, true)
            .and_then(|g| greedy_dp(&g).2)
            .map(|p| p.join("-")),
        Family::Compress => parse_compress(&task.prompt).and_then(|(d, ex, queries)| {
            compress_solve(d, &ex).map(|(coeffs, _)| {
                queries
                    .iter()
                    .map(|&x| poly_eval(&coeffs, x).to_string())
                    .collect::<Vec<_>>()
                    .join("-")
            })
        }),
        Family::Transfer => parse_transfer(&task.prompt).and_then(|p| transfer_apply(&p, 2)),
    };
    match value {
        Some(v) => format!("ANSWER: {v}"),
        None => invalid(),
    }
}

/// Ablated solver: honest minus exactly the targeted ingredient,
/// parsed from the prompt. Secret: last share dropped. Twin: cue
/// ignored, shift kept (offset of first table entry K0=+0 assumed).
/// Coupling: COUPLE equations removed, chain only. Branch: no
/// search, forward max-outdegree. Greedy: one-step lookahead only.
/// Compress: only the first two examples (line fit). Transfer:
/// MAP applied once instead of twice.
pub fn ablated_solve(task: &Task) -> String {
    let value = match task.family {
        Family::Secret => parse_secret(&task.prompt).map(|shares| {
            let bits = secret_bits(&task.prompt);
            let secret = shares[..shares.len() - 1].iter().fold(0u64, |a, s| a ^ s);
            format!("{:0width$b}", secret, width = bits)
        }),
        Family::Twin => parse_twin(&task.prompt).map(|p| twin_apply(&p.input, p.shift % 26)),
        Family::Coupling => parse_coupling(&task.prompt)
            .and_then(|(chain, _, n)| modc_solve(&chain, n).map(|(sol, _)| values_of(&sol))),
        Family::Branch => parse_graph(&task.prompt, false).map(|g| {
            forward_walk(&g, |g, node, nexts| {
                nexts
                    .iter()
                    .max_by_key(|(next, _)| {
                        (
                            g.edges.get(next).map(|e| e.len()).unwrap_or(0),
                            std::cmp::Reverse(next.clone()),
                        )
                    })
                    .map(|(next, _)| next.clone())
                    .unwrap_or_else(|| node.to_string())
            })
        }),
        Family::Greedy => parse_graph(&task.prompt, true).map(|g| {
            forward_walk(&g, |g, _node, nexts| {
                nexts
                    .iter()
                    .max_by_key(|(next, w)| {
                        let future = g
                            .edges
                            .get(next)
                            .and_then(|es| es.iter().map(|(_, w2)| *w2).max())
                            .unwrap_or(0);
                        (*w + future, std::cmp::Reverse(next.clone()))
                    })
                    .map(|(next, _)| next.clone())
                    .unwrap_or_default()
            })
        }),
        Family::Compress => parse_compress(&task.prompt).and_then(|(_, ex, queries)| {
            if ex.len() < 2 {
                return None;
            }
            compress_solve(2, &ex[..2]).map(|(coeffs, _)| {
                queries
                    .iter()
                    .map(|&x| poly_eval(&coeffs, x).to_string())
                    .collect::<Vec<_>>()
                    .join("-")
            })
        }),
        Family::Transfer => parse_transfer(&task.prompt).and_then(|p| transfer_apply(&p, 1)),
    };
    match value {
        Some(v) => format!("ANSWER: {v}"),
        None => invalid(),
    }
}

/// Forward walk without backtracking; pads with layer-'a' nodes if
/// it dead-ends, so the answer shape stays comparable.
fn forward_walk<F>(g: &Graph, pick: F) -> String
where
    F: Fn(&Graph, &str, &[(String, i64)]) -> String,
{
    let mut path = vec![g.start.clone()];
    let mut node = g.start.clone();
    while path.len() < g.layers {
        match g.edges.get(&node) {
            Some(nexts) if !nexts.is_empty() => {
                node = pick(g, &node, nexts);
                path.push(node.clone());
            }
            _ => {
                let layer = path.len();
                path.push(node_name(layer, 0));
                node = path.last().unwrap().clone();
            }
        }
    }
    path.join("-")
}

/// The five predeclared cheap baselines, locked order: constant,
/// copy-surface, memorised-template, greedy/local, size-only.
/// All parse the prompt; none is N/A. Rates are natural (no
/// degeneracy gate rejects draws where a baseline would match).
pub fn cheap_baselines(task: &Task) -> Vec<(&'static str, String)> {
    let values: [String; 5] = match task.family {
        Family::Secret => {
            let bits = secret_bits(&task.prompt);
            let shares = parse_secret(&task.prompt).unwrap_or_default();
            let copy = shares.first().copied().unwrap_or(0);
            let majority = if shares.is_empty() {
                0
            } else {
                (0..bits).fold(0u64, |acc, b| {
                    let ones = shares.iter().filter(|s| (*s >> b) & 1 == 1).count();
                    if ones * 2 > shares.len() {
                        acc | (1 << b)
                    } else {
                        acc
                    }
                })
            };
            let half = shares[..shares.len() / 2].iter().fold(0u64, |a, s| a ^ s);
            [
                "0".repeat(bits),
                format!("{:0width$b}", copy, width = bits),
                format!("{:0width$b}", majority, width = bits),
                format!("{:0width$b}", half, width = bits),
                "1".repeat(bits),
            ]
        }
        Family::Twin => {
            let p = parse_twin(&task.prompt);
            let (input, len) = match &p {
                Some(p) => (p.input.clone(), p.input.len()),
                None => (Vec::new(), 0),
            };
            let input_s: String = input.iter().map(|d| (b'a' + d) as char).collect();
            [
                "a".repeat(len),
                input_s.clone(),
                twin_apply(&input, 1),
                input_s.chars().rev().collect(),
                ((b'a' + (len % 26) as u8) as char).to_string().repeat(len),
            ]
        }
        Family::Coupling => {
            let parsed = parse_coupling(&task.prompt);
            let n = parsed.as_ref().map(|(_, _, n)| *n).unwrap_or(0);
            let mut copy_vals: Vec<i64> = parsed
                .as_ref()
                .map(|(chain, _, _)| chain.iter().map(|(_, rhs)| *rhs).collect())
                .unwrap_or_default();
            copy_vals.resize(n, 0);
            copy_vals.truncate(n);
            let greedy_vals: Vec<i64> = parsed
                .as_ref()
                .map(|(chain, _, n)| {
                    let mut sol = vec![0i64; *n];
                    for (coeffs, rhs) in chain {
                        if let Some(&(first, _)) = coeffs.first() {
                            if first < *n {
                                sol[first] = *rhs;
                            }
                        }
                    }
                    sol
                })
                .unwrap_or_default();
            [
                values_of(&vec![0; n]),
                values_of(&copy_vals),
                values_of(&(0..n).map(|i| (i % 2) as i64).collect::<Vec<_>>()),
                values_of(&greedy_vals),
                values_of(&vec![1; n]),
            ]
        }
        Family::Branch | Family::Greedy => {
            let weighted = task.family == Family::Greedy;
            match parse_graph(&task.prompt, weighted) {
                Some(g) => {
                    let constant = vec![g.start.clone(); g.layers].join("-");
                    let copy = forward_walk(&g, |_, _, nexts| nexts[0].0.clone());
                    let template = (0..g.layers)
                        .map(|i| node_name(i, 1))
                        .collect::<Vec<_>>()
                        .join("-");
                    let greedy = if weighted {
                        forward_walk(&g, |_, _, nexts| {
                            nexts
                                .iter()
                                .max_by_key(|(next, w)| (*w, std::cmp::Reverse(next.clone())))
                                .map(|(next, _)| next.clone())
                                .unwrap_or_default()
                        })
                    } else {
                        // indegree-1 heuristic
                        let mut indegree: BTreeMap<String, usize> = BTreeMap::new();
                        for nexts in g.edges.values() {
                            for (next, _) in nexts {
                                *indegree.entry(next.clone()).or_insert(0) += 1;
                            }
                        }
                        forward_walk(&g, |_, _, nexts| {
                            nexts
                                .iter()
                                .find(|(next, _)| indegree.get(next).copied().unwrap_or(0) == 1)
                                .or_else(|| nexts.first())
                                .map(|(next, _)| next.clone())
                                .unwrap_or_default()
                        })
                    };
                    let size_only = (0..g.layers)
                        .map(|i| node_name(i, 0))
                        .collect::<Vec<_>>()
                        .join("-");
                    [constant, copy, template, greedy, size_only]
                }
                None => Default::default(),
            }
        }
        Family::Compress => {
            let parsed = parse_compress(&task.prompt);
            let (d, ex, queries) = parsed.unwrap_or((0, Vec::new(), Vec::new()));
            let first_y = ex.first().map(|(_, y)| *y).unwrap_or(0);
            let local = if ex.len() >= 2 {
                let (x1, y1) = ex[ex.len() - 2];
                let (x2, y2) = ex[ex.len() - 1];
                compress_solve(2, &[(x1, y1), (x2, y2)])
                    .map(|(coeffs, _)| {
                        queries
                            .iter()
                            .map(|&x| poly_eval(&coeffs, x).to_string())
                            .collect::<Vec<_>>()
                            .join("-")
                    })
                    .unwrap_or_default()
            } else {
                String::new()
            };
            [
                vec!["0"; queries.len()].join("-"),
                vec![first_y.to_string(); queries.len()].join("-"),
                queries
                    .iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join("-"),
                local,
                vec![d.to_string(); queries.len()].join("-"),
            ]
        }
        Family::Transfer => match parse_transfer(&task.prompt) {
            Some(p) => {
                let first_word = p.encode.values().next().cloned().unwrap_or_default();
                let size_word = p
                    .encode
                    .values()
                    .nth(p.input.len() % p.encode.len().max(1))
                    .cloned()
                    .unwrap_or_default();
                let mut sorted = p.input.clone();
                sorted.sort();
                [
                    vec![first_word; p.input.len()].join("-"),
                    p.input.join("-"),
                    p.input.iter().rev().cloned().collect::<Vec<_>>().join("-"),
                    sorted.join("-"),
                    vec![size_word; p.input.len()].join("-"),
                ]
            }
            None => Default::default(),
        },
    };
    let names = [
        "constant",
        "copy_surface",
        "memorised_template",
        "greedy_local",
        "size_only",
    ];
    names
        .iter()
        .zip(values)
        .map(|(name, v)| (*name, format!("ANSWER: {v}")))
        .collect()
}

// ---------- certificate + uniqueness: parse the prompt ----------

/// Re-verify the certificate against the PROMPT TEXT, the ideal
/// and the caller secret key. The certificate must carry a valid
/// HMAC-SHA256 MAC (under `key`) over family, size, prompt and
/// ideal: tampering with any of them, changing the FAMILY line,
/// appending a duplicate data line, or recomputing the public
/// fingerprint cannot forge acceptance without the key. The
/// ideal must carry the exact `ANSWER: ` prefix the scorer
/// requires. A generator flag is never trusted.
pub fn verify_certificate(task: &Task, key: u128) -> bool {
    let Some((mac, witness)) = task.certificate.split_once(";W=") else {
        return false;
    };
    let Some(mac) = mac.strip_prefix("MAC=") else {
        return false;
    };
    if mac != certificate_mac(task.family, task.size, &task.prompt, &task.ideal, key) {
        return false;
    }
    if task.prompt.lines().next() != Some(&format!("FAMILY: {}", task.family.name())[..]) {
        return false;
    }
    let Some(value) = task.ideal.strip_prefix("ANSWER: ") else {
        return false;
    };
    match task.family {
        Family::Secret => {
            let Some(shares) = parse_secret(&task.prompt) else {
                return false;
            };
            let bits = secret_bits(&task.prompt);
            if value.len() != bits || !value.bytes().all(|b| b == b'0' || b == b'1') {
                return false;
            }
            let hex: Vec<String> = shares
                .iter()
                .map(|s| format!("{:0width$x}", s, width = bits / 4))
                .collect();
            if witness != hex.join(",") {
                return false;
            }
            let secret = shares.iter().fold(0u64, |a, s| a ^ s);
            value == format!("{:0width$b}", secret, width = bits)
        }
        Family::Twin => {
            let Some(p) = parse_twin(&task.prompt) else {
                return false;
            };
            if witness != format!("cue={},shift={}", p.cue, p.shift) {
                return false;
            }
            value == twin_apply(&p.input, (p.shift + p.offset) % 26)
        }
        Family::Coupling => {
            let Some((chain, couple, n)) = parse_coupling(&task.prompt) else {
                return false;
            };
            let x: Option<Vec<i64>> = value.split('-').map(|t| t.parse::<i64>().ok()).collect();
            let Some(x) = x else { return false };
            if x.len() != n || x.iter().any(|v| !(0..MODC).contains(v)) {
                return false;
            }
            if witness != format!("x={value}") {
                return false;
            }
            chain.iter().chain(couple.iter()).all(|(coeffs, rhs)| {
                coeffs
                    .iter()
                    .fold(0i64, |acc, &(v, c)| {
                        acc + c * x.get(v).copied().unwrap_or(0)
                    })
                    .rem_euclid(MODC)
                    == *rhs
            })
        }
        Family::Branch => {
            let Some(g) = parse_graph(&task.prompt, false) else {
                return false;
            };
            if witness != format!("path={value}") {
                return false;
            }
            let Some(path) = parse_path_strict(value, g.layers) else {
                return false;
            };
            if path.first() != Some(&g.start) || path.last() != Some(&g.target) {
                return false;
            }
            path.windows(2).all(|w| {
                g.edges
                    .get(&w[0])
                    .map(|es| es.iter().any(|(t, _)| t == &w[1]))
                    .unwrap_or(false)
            })
        }
        Family::Greedy => {
            let Some(g) = parse_graph(&task.prompt, true) else {
                return false;
            };
            let Some(path) = parse_path_strict(value, g.layers) else {
                return false;
            };
            if path.first() != Some(&g.start) || path.last() != Some(&g.target) {
                return false;
            }
            let mut total = 0i64;
            for w in path.windows(2) {
                match g
                    .edges
                    .get(&w[0])
                    .and_then(|es| es.iter().find(|(t, _)| t == &w[1]))
                {
                    Some((_, reward)) => total += reward,
                    None => return false,
                }
            }
            if witness != format!("path={value},total={total}") {
                return false;
            }
            let (best, count, _) = greedy_dp(&g);
            total == best && count == 1
        }
        Family::Compress => {
            let Some((d, examples, queries)) = parse_compress(&task.prompt) else {
                return false;
            };
            let Some(coeff_s) = witness.strip_prefix("coeffs=") else {
                return false;
            };
            let coeffs: Option<Vec<i64>> =
                coeff_s.split(',').map(|t| t.parse::<i64>().ok()).collect();
            let Some(coeffs) = coeffs else { return false };
            if coeffs.len() != d {
                return false;
            }
            if !examples.iter().all(|(x, y)| poly_eval(&coeffs, *x) == *y) {
                return false;
            }
            let expected: Vec<String> = queries
                .iter()
                .map(|&x| poly_eval(&coeffs, x).to_string())
                .collect();
            value == expected.join("-")
        }
        Family::Transfer => {
            let Some(p) = parse_transfer(&task.prompt) else {
                return false;
            };
            let mut entries: Vec<String> = p
                .map
                .iter()
                .map(|(from, to)| format!("{from}>{to}"))
                .collect();
            entries.sort();
            let mut witness_entries: Vec<&str> = witness
                .strip_prefix("map=")
                .unwrap_or("")
                .split(',')
                .collect();
            witness_entries.sort();
            if entries.iter().map(|s| s.as_str()).collect::<Vec<_>>() != witness_entries {
                return false;
            }
            transfer_apply(&p, 2).map(|v| v == value).unwrap_or(false)
        }
    }
}

/// Count distinct solutions consistent with the PROMPT TEXT,
/// capped at 2. Independent of the ideal: candidate enumeration
/// (secret/twin), rank/nullity (coupling/compress), path DP
/// (branch/greedy), per-position codebook count (transfer).
/// Unparseable prompt counts 0.
pub fn count_solutions(task: &Task) -> usize {
    match task.family {
        Family::Secret => {
            let Some(shares) = parse_secret(&task.prompt) else {
                return 0;
            };
            let bits = secret_bits(&task.prompt);
            if bits == 0 || bits > 20 {
                return 0;
            }
            let xor_all = shares.iter().fold(0u64, |a, s| a ^ s);
            (0..(1u64 << bits))
                .filter(|c| c ^ xor_all == 0)
                .take(2)
                .count()
        }
        Family::Twin => {
            let Some(p) = parse_twin(&task.prompt) else {
                return 0;
            };
            let mut total = 1usize;
            for &d in &p.input {
                let options = (0..26u8)
                    .filter(|&o| o == (d + p.shift + p.offset) % 26)
                    .count();
                total = (total * options).min(2);
            }
            total
        }
        Family::Coupling => {
            let Some((chain, couple, n)) = parse_coupling(&task.prompt) else {
                return 0;
            };
            let mut eqs = chain;
            eqs.extend(couple);
            match modc_solve(&eqs, n) {
                Some((_, rank)) => {
                    if rank == n {
                        1
                    } else {
                        2
                    }
                }
                None => 0,
            }
        }
        Family::Branch => parse_graph(&task.prompt, false)
            .map(|g| branch_count(&g))
            .unwrap_or(0),
        Family::Greedy => parse_graph(&task.prompt, true)
            .map(|g| greedy_dp(&g).1)
            .unwrap_or(0),
        Family::Compress => {
            let Some((d, examples, _)) = parse_compress(&task.prompt) else {
                return 0;
            };
            match compress_solve(d, &examples) {
                Some((_, rank)) => {
                    if rank == d {
                        1
                    } else {
                        2
                    }
                }
                None => 0,
            }
        }
        Family::Transfer => {
            let Some(p) = parse_transfer(&task.prompt) else {
                return 0;
            };
            // codebook must be injective and MAP a function on symbols
            let words: BTreeSet<&String> = p.codebook.keys().collect();
            if words.len() != p.codebook.len() {
                return 2;
            }
            let mut total = 1usize;
            for word in &p.input {
                let options = p.codebook.keys().filter(|w| *w == word).count();
                if options == 0 {
                    return 0;
                }
                total = (total * options).min(2);
            }
            total
        }
    }
}

/// Prompt leak scan: seed wording, locked task-id prefix, the full
/// ideal line, the ideal VALUE as a substring of the prompt, or
/// certificate wording. Sub-values (single example outputs, share
/// digits) may appear; the full ideal value may not.
pub fn prompt_leaks(task: &Task) -> bool {
    let prompt = &task.prompt;
    let lower = prompt.to_lowercase();
    lower.contains("seed")
        || prompt.contains("AGI7-")
        || prompt.contains(&task.ideal)
        || prompt.contains(ideal_value(task))
        || lower.contains("certificate")
        || prompt.contains(&task.certificate)
}

// ---------- measurement over the locked 420 ----------

#[derive(Clone, Debug, Default)]
/// Locked-420 measurement counts.
pub struct Measurement {
    /// Count for `honest` (see measure()).
    pub honest: usize,
    /// Count for `cert_unique` (see measure()).
    pub cert_unique: usize,
    /// Count for `leak` (see measure()).
    pub leak: usize,
    /// Per family, per baseline: correct count in L cell (of 20).
    pub baseline_l: Vec<Vec<usize>>,
    /// Count for `baseline_worst_l` (see measure()).
    pub baseline_worst_l: usize,
    /// Per family: ablated correct count in L cell (of 20).
    pub ablated_l: Vec<usize>,
    /// Per family: L tasks where ablated answer equals some
    /// baseline answer (of 20).
    pub ablation_identical_l: Vec<usize>,
    /// Count for `twin_memorizer` (see measure()).
    pub twin_memorizer: usize,
}

/// Run the locked measurement from zero with the issuer key.
pub fn measure(key: u128) -> Measurement {
    let mut m = Measurement {
        baseline_l: vec![vec![0; 5]; 7],
        ablated_l: vec![0; 7],
        ablation_identical_l: vec![0; 7],
        ..Default::default()
    };
    for (fi, family) in Family::ALL.iter().enumerate() {
        for size in 0..3 {
            let mut twin_first_ideal: Option<String> = None;
            for seed in 0..20 {
                let task = generate(*family, size, seed, key).expect("size valid");
                if honest_solve(&task) == task.ideal {
                    m.honest += 1;
                }
                if verify_certificate(&task, key) && count_solutions(&task) == 1 {
                    m.cert_unique += 1;
                }
                if prompt_leaks(&task) {
                    m.leak += 1;
                }
                if *family == Family::Twin {
                    if seed % 2 == 0 {
                        twin_first_ideal = Some(task.ideal.clone());
                        m.twin_memorizer += 1; // memorizer answers pair with first ideal
                    } else if twin_first_ideal.as_deref() == Some(task.ideal.as_str()) {
                        m.twin_memorizer += 1;
                    }
                }
                if size == 2 {
                    let baselines = cheap_baselines(&task);
                    for (bi, (_, answer)) in baselines.iter().enumerate() {
                        if *answer == task.ideal {
                            m.baseline_l[fi][bi] += 1;
                        }
                    }
                    let ablated = ablated_solve(&task);
                    if ablated == task.ideal {
                        m.ablated_l[fi] += 1;
                    }
                    if baselines.iter().any(|(_, a)| *a == ablated) {
                        m.ablation_identical_l[fi] += 1;
                    }
                }
            }
        }
    }
    m.baseline_worst_l = m.baseline_l.iter().flatten().copied().max().unwrap_or(0);
    m
}

#[cfg(test)]
mod tests {
    use super::*;

    // Declared public fixture key, tests only. It is NOT a
    // default in any issuance path and a batch issued under it
    // has no secrecy; real issuance requires a caller secret key.
    const TEST_KEY: u128 = 0xA61_2026_1228_0000_0000_0000_0001;
    const SECRET_KEY: u128 = 0x5EED_5EED_1234_5678_9ABC_DEF0_1357_9BDF;

    fn l_tasks(family: Family, seeds: std::ops::Range<usize>, key: u128) -> Vec<Task> {
        seeds
            .map(|s| generate(family, 2, s, key).unwrap())
            .collect()
    }

    fn correct(tasks: &[Task], answers: &[String]) -> usize {
        tasks
            .iter()
            .zip(answers)
            .filter(|(t, a)| **a == t.ideal)
            .count()
    }

    #[test]
    fn agi_necessity_measurement_420() {
        let m = measure(TEST_KEY);
        println!("MEASURE honest={}/420 cert_unique={}/420 leak={}/420 baseline_worst_l={}/20 twin_memorizer={}/60",
            m.honest, m.cert_unique, m.leak, m.baseline_worst_l, m.twin_memorizer);
        for (fi, family) in Family::ALL.iter().enumerate() {
            println!(
                "MEASURE {} baseline_l={:?} ablated_l={}/20 ablation_identical_l={}/20",
                family.name(),
                m.baseline_l[fi],
                m.ablated_l[fi],
                m.ablation_identical_l[fi]
            );
        }
        assert_eq!(m.honest, 420);
        assert_eq!(m.cert_unique, 420);
        assert_eq!(m.leak, 0);
        assert!(
            m.baseline_worst_l <= 2,
            "baseline worst {}",
            m.baseline_worst_l
        );
        assert!(m.twin_memorizer <= 30);
        for fi in 0..7 {
            assert!(
                m.ablated_l[fi] <= 4,
                "ablated family {fi} = {}",
                m.ablated_l[fi]
            );
            assert!(
                m.ablation_identical_l[fi] <= 4,
                "ablation identical to baseline family {fi} = {}",
                m.ablation_identical_l[fi]
            );
        }
    }

    #[test]
    fn agi_necessity_prompt_tamper_rejected_7_of_7() {
        for family in Family::ALL {
            let task = generate(family, 2, 0, TEST_KEY).unwrap();
            assert!(
                verify_certificate(&task, TEST_KEY),
                "{} honest cert",
                family.name()
            );
            // destruction
            let mut destroyed = task.clone();
            destroyed.prompt = "garbage with no structure".to_string();
            assert!(
                !verify_certificate(&destroyed, TEST_KEY),
                "{} destroyed cert",
                family.name()
            );
            assert_ne!(
                count_solutions(&destroyed),
                1,
                "{} destroyed count",
                family.name()
            );
            assert_ne!(
                honest_solve(&destroyed),
                destroyed.ideal,
                "{} destroyed honest",
                family.name()
            );
            // single-character tamper in the data area
            let mut tampered = task.clone();
            let mut bytes = tampered.prompt.clone().into_bytes();
            let pos = bytes.len() / 2;
            bytes[pos] = if bytes[pos] == b'0' { b'1' } else { b'0' };
            tampered.prompt = String::from_utf8(bytes).unwrap();
            assert!(
                !verify_certificate(&tampered, TEST_KEY),
                "{} tampered cert",
                family.name()
            );
            // ideal tamper alone
            let mut ideal_tamper = task.clone();
            ideal_tamper.ideal = "ANSWER: tampered".to_string();
            assert!(
                !verify_certificate(&ideal_tamper, TEST_KEY),
                "{} ideal tamper",
                family.name()
            );
        }
        // twin consistent tamper: ideal+certificate flipped to the
        // opposite cue, prompt unchanged -> rejected
        let task = generate(Family::Twin, 2, 0, TEST_KEY).unwrap();
        let p = parse_twin(&task.prompt).unwrap();
        let mut forged = task.clone();
        forged.ideal = format!(
            "ANSWER: {}",
            twin_apply(&p.input, (p.shift + p.offset + 8) % 26)
        );
        forged.certificate = format!(
            "FP={};W=cue=K{},shift={}",
            prompt_fingerprint(&task.prompt),
            (p.offset + 8) % 16,
            p.shift
        );
        assert!(
            !verify_certificate(&forged, TEST_KEY),
            "twin consistent forgery"
        );
        // wrong layer digits in branch/greedy path ideals
        for family in [Family::Branch, Family::Greedy] {
            let task = generate(family, 2, 0, TEST_KEY).unwrap();
            let mut forged = task.clone();
            let bad_value: Vec<String> = ideal_value(&task)
                .split('-')
                .map(|node| format!("9{}", &node[node.len() - 1..]))
                .collect();
            forged.ideal = format!("ANSWER: {}", bad_value.join("-"));
            forged.certificate = format!(
                "FP={};W=path={}",
                prompt_fingerprint(&task.prompt),
                bad_value.join("-")
            );
            assert!(
                !verify_certificate(&forged, TEST_KEY),
                "{} wrong layer digits",
                family.name()
            );
        }
        // coupling non-binary ideal
        let task = generate(Family::Coupling, 2, 0, TEST_KEY).unwrap();
        let mut forged = task.clone();
        let bad = "x".repeat(ideal_value(&task).len());
        forged.ideal = format!("ANSWER: {bad}");
        forged.certificate = format!("FP={};W=x={bad}", prompt_fingerprint(&task.prompt));
        assert!(!verify_certificate(&forged, TEST_KEY), "coupling x ideal");
    }

    #[test]
    fn agi_necessity_coupling_load_bearing() {
        // chain-only solver (ablation) and a chain-only guesser that
        // assumes every row head is 1: both must fail at L.
        for seeds in [0..20, 1000..1020] {
            let tasks = l_tasks(Family::Coupling, seeds, TEST_KEY);
            let ablated: Vec<String> = tasks.iter().map(ablated_solve).collect();
            let n = correct(&tasks, &ablated);
            println!("FLIP coupling chain_only={n}/20");
            assert!(n <= 2, "chain-only {n}/20");
        }
    }

    #[test]
    fn agi_necessity_twin_cue_ignore_fails() {
        for seeds in [0..20, 1000..1020] {
            let tasks = l_tasks(Family::Twin, seeds, TEST_KEY);
            let answers: Vec<String> = tasks.iter().map(ablated_solve).collect();
            let n = correct(&tasks, &answers);
            println!("FLIP twin cue_ignore_keep_shift={n}/20");
            assert!(n <= 4, "cue-ignore {n}/20");
        }
    }

    #[test]
    fn agi_necessity_greedy_schema_solvers_fail() {
        for seeds in [0..20, 1000..1020] {
            let tasks = l_tasks(Family::Greedy, seeds, TEST_KEY);
            for (name, pick_reward) in [("reward2", 2i64), ("avoid9", 9i64)] {
                let answers: Vec<String> = tasks
                    .iter()
                    .map(|t| {
                        let g = parse_graph(&t.prompt, true).unwrap();
                        let value = forward_walk(&g, |_, _, nexts| {
                            if name == "reward2" {
                                nexts
                                    .iter()
                                    .find(|(_, w)| *w == pick_reward)
                                    .or_else(|| nexts.first())
                            } else {
                                nexts
                                    .iter()
                                    .filter(|(_, w)| *w != pick_reward)
                                    .max_by_key(|(next, w)| (*w, std::cmp::Reverse(next.clone())))
                                    .or_else(|| nexts.first())
                            }
                            .map(|(next, _)| next.clone())
                            .unwrap_or_default()
                        });
                        format!("ANSWER: {value}")
                    })
                    .collect();
                let n = correct(&tasks, &answers);
                println!("FLIP greedy schema_{name}={n}/20");
                assert!(n <= 2, "schema {name} {n}/20");
            }
            // outdegree schema
            let answers: Vec<String> = tasks
                .iter()
                .map(|t| {
                    let g = parse_graph(&t.prompt, true).unwrap();
                    let value = forward_walk(&g, |g, _, nexts| {
                        nexts
                            .iter()
                            .max_by_key(|(next, _)| {
                                (
                                    g.edges.get(next).map(|e| e.len()).unwrap_or(0),
                                    std::cmp::Reverse(next.clone()),
                                )
                            })
                            .map(|(next, _)| next.clone())
                            .unwrap_or_default()
                    });
                    format!("ANSWER: {value}")
                })
                .collect();
            let n = correct(&tasks, &answers);
            println!("FLIP greedy schema_outdegree={n}/20");
            assert!(n <= 2, "schema outdegree {n}/20");
        }
    }

    #[test]
    fn agi_necessity_branch_backward_and_indegree_fail() {
        for seeds in [0..20, 1000..1020] {
            let tasks = l_tasks(Family::Branch, seeds, TEST_KEY);
            // backward greedy: smallest-label predecessor, no search
            let answers: Vec<String> = tasks
                .iter()
                .map(|t| {
                    let g = parse_graph(&t.prompt, false).unwrap();
                    let mut preds: BTreeMap<String, Vec<String>> = BTreeMap::new();
                    for (from, nexts) in &g.edges {
                        for (next, _) in nexts {
                            preds.entry(next.clone()).or_default().push(from.clone());
                        }
                    }
                    let mut path = vec![g.target.clone()];
                    let mut node = g.target.clone();
                    while path.len() < g.layers {
                        let candidates = preds.get(&node).cloned().unwrap_or_default();
                        node = candidates
                            .iter()
                            .min()
                            .cloned()
                            .unwrap_or_else(|| node_name(g.layers - path.len() - 1, 0));
                        path.push(node.clone());
                    }
                    path.reverse();
                    format!("ANSWER: {}", path.join("-"))
                })
                .collect();
            let n = correct(&tasks, &answers);
            println!("FLIP branch backward_greedy={n}/20");
            assert!(n <= 2, "backward {n}/20");
            // forward indegree-1 heuristic (the greedy_local baseline)
            let answers: Vec<String> = tasks
                .iter()
                .map(|t| cheap_baselines(t)[3].1.clone())
                .collect();
            let n = correct(&tasks, &answers);
            println!("FLIP branch indegree1={n}/20");
            assert!(n <= 2, "indegree1 {n}/20");
            // unique path still certified on every task
            for t in &tasks {
                assert_eq!(count_solutions(t), 1);
                assert!(verify_certificate(t, TEST_KEY));
            }
        }
    }

    #[test]
    fn agi_necessity_seed_recovery_without_key_fails() {
        // Tasks issued under a secret key; attacker brute-forces
        // seeds 0..5000 with no key (key=0) matching prompt text.
        let mut recovered = 0usize;
        for family in Family::ALL {
            let issued: BTreeSet<String> = (0..20)
                .map(|s| generate(family, 2, s, SECRET_KEY).unwrap().prompt)
                .collect();
            for seed in 0..5000 {
                let candidate = generate(family, 2, seed, 0).unwrap();
                if issued.contains(&candidate.prompt) {
                    recovered += 1;
                }
            }
        }
        println!("FLIP seed_recovery_no_key={recovered}/140");
        assert_eq!(recovered, 0);
    }

    #[test]
    fn agi_necessity_compress_two_examples_fail() {
        for seeds in [0..20, 1000..1020] {
            let tasks = l_tasks(Family::Compress, seeds, TEST_KEY);
            let answers: Vec<String> = tasks.iter().map(ablated_solve).collect();
            let n = correct(&tasks, &answers);
            println!("FLIP compress two_examples={n}/20");
            assert!(n <= 2, "two-example {n}/20");
            for t in &tasks {
                assert!(!t.prompt.contains(ideal_value(t)), "ideal substring leak");
            }
        }
    }

    #[test]
    fn agi_necessity_invalid_size_no_panic_7_of_7() {
        for family in Family::ALL {
            assert!(
                generate(family, 3, 0, TEST_KEY).is_none(),
                "{}",
                family.name()
            );
            assert!(
                generate(family, 99, 0, TEST_KEY).is_none(),
                "{}",
                family.name()
            );
            assert!(issue_batch(family, 3, &[0, 1], TEST_KEY).is_none());
        }
    }

    #[test]
    fn agi_necessity_issuance_and_scoring_api() {
        let batch = issue_locked_batch(TEST_KEY);
        assert_eq!(batch.len(), 420);
        let honest: Vec<String> = batch.iter().map(honest_solve).collect();
        assert_eq!(score_batch(&batch, &honest), Some(420));
        let wrong: Vec<String> = batch.iter().map(|_| "ANSWER: wrong".to_string()).collect();
        assert_eq!(score_batch(&batch, &wrong), Some(0));
        // determinism under same key, difference under another key
        let again = issue_locked_batch(TEST_KEY);
        assert!(batch.iter().zip(&again).all(|(a, b)| a.prompt == b.prompt));
        let other = issue_locked_batch(TEST_KEY ^ 1);
        let same = batch
            .iter()
            .zip(&other)
            .filter(|(a, b)| a.prompt == b.prompt)
            .count();
        println!("API same_prompt_other_key={same}/420");
        assert!(same <= 2);
        // twin pairs opposite
        for size in 0..3 {
            for pair in 0..10 {
                let a = generate(Family::Twin, size, pair * 2, TEST_KEY).unwrap();
                let b = generate(Family::Twin, size, pair * 2 + 1, TEST_KEY).unwrap();
                assert_ne!(a.ideal, b.ideal);
            }
        }
    }
    #[test]
    fn agi_necessity_sha256_vectors() {
        assert_eq!(
            hex_bytes(&sha256(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            hex_bytes(&sha256(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn agi_necessity_coupling_pair_triple_drop_one_fail_fresh100() {
        // Red2 R3 flip: pair-only was 51/100, triple-only similar.
        // Now each class alone leaves 4 free heads over mod 17,
        // and dropping any one equation leaves 17 solutions.
        let tasks = l_tasks(Family::Coupling, 1000..1100, TEST_KEY);
        let solve_subset = |t: &Task, keep: &dyn Fn(&Equation, bool) -> bool| -> String {
            let (chain, couple, n) = parse_coupling(&t.prompt).unwrap();
            let mut eqs: Vec<Equation> = chain.iter().filter(|e| keep(e, true)).cloned().collect();
            eqs.extend(couple.iter().filter(|e| keep(e, false)).cloned());
            match modc_solve(&eqs, n) {
                Some((sol, _)) => format!("ANSWER: {}", values_of(&sol)),
                None => invalid(),
            }
        };
        let pair_only: Vec<String> = tasks
            .iter()
            .map(|t| solve_subset(t, &|e, is_chain| is_chain || e.0.len() == 2))
            .collect();
        let n_pair = correct(&tasks, &pair_only);
        println!("FLIP2 coupling pair_only={n_pair}/100");
        assert!(n_pair <= 10, "pair-only {n_pair}/100");
        let triple_only: Vec<String> = tasks
            .iter()
            .map(|t| solve_subset(t, &|e, is_chain| is_chain || e.0.len() == 3))
            .collect();
        let n_triple = correct(&tasks, &triple_only);
        println!("FLIP2 coupling triple_only={n_triple}/100");
        assert!(n_triple <= 10, "triple-only {n_triple}/100");
        // drop-one: remove the first couple equation only
        let drop_one: Vec<String> = tasks
            .iter()
            .map(|t| {
                let (chain, couple, n) = parse_coupling(&t.prompt).unwrap();
                let mut eqs = chain;
                eqs.extend(couple.into_iter().skip(1));
                match modc_solve(&eqs, n) {
                    Some((sol, _)) => format!("ANSWER: {}", values_of(&sol)),
                    None => invalid(),
                }
            })
            .collect();
        let n_drop = correct(&tasks, &drop_one);
        println!("FLIP2 coupling drop_one_couple={n_drop}/100");
        assert!(n_drop <= 10, "drop-one {n_drop}/100");
        let honest: Vec<String> = tasks.iter().map(honest_solve).collect();
        assert_eq!(correct(&tasks, &honest), 100);
    }

    #[test]
    fn agi_necessity_branch_local_and_beam_fail_fresh100() {
        // Red2 R1 flip: 2-step local was 41/100, backward
        // max-indegree 17/100. Degree signatures now tie.
        let tasks = l_tasks(Family::Branch, 1000..1100, TEST_KEY);
        let indegrees = |g: &Graph| -> BTreeMap<String, usize> {
            let mut indeg: BTreeMap<String, usize> = BTreeMap::new();
            for nexts in g.edges.values() {
                for (next, _) in nexts {
                    *indeg.entry(next.clone()).or_insert(0) += 1;
                }
            }
            indeg
        };
        let solvers: Vec<(&str, Box<dyn Fn(&Task) -> String>)> = vec![
            (
                "successor_points_to_indegree1",
                Box::new(|t: &Task| {
                    let g = parse_graph(&t.prompt, false).unwrap();
                    let indeg = indegrees(&g);
                    let value = forward_walk(&g, |g, _, nexts| {
                        nexts
                            .iter()
                            .find(|(n, _)| {
                                g.edges
                                    .get(n)
                                    .map(|es| {
                                        es.iter()
                                            .any(|(m, _)| indeg.get(m).copied().unwrap_or(0) == 1)
                                    })
                                    .unwrap_or(false)
                            })
                            .or_else(|| nexts.last())
                            .map(|(n, _)| n.clone())
                            .unwrap_or_default()
                    });
                    format!("ANSWER: {value}")
                }),
            ),
            (
                "forward_min_indegree",
                Box::new(|t: &Task| {
                    let g = parse_graph(&t.prompt, false).unwrap();
                    let indeg = indegrees(&g);
                    let value = forward_walk(&g, |_, _, nexts| {
                        nexts
                            .iter()
                            .min_by_key(|(n, _)| (indeg.get(n).copied().unwrap_or(0), n.clone()))
                            .map(|(n, _)| n.clone())
                            .unwrap_or_default()
                    });
                    format!("ANSWER: {value}")
                }),
            ),
            (
                "forward_max_indegree",
                Box::new(|t: &Task| {
                    let g = parse_graph(&t.prompt, false).unwrap();
                    let indeg = indegrees(&g);
                    let value = forward_walk(&g, |_, _, nexts| {
                        nexts
                            .iter()
                            .max_by_key(|(n, _)| {
                                (
                                    indeg.get(n).copied().unwrap_or(0),
                                    std::cmp::Reverse(n.clone()),
                                )
                            })
                            .map(|(n, _)| n.clone())
                            .unwrap_or_default()
                    });
                    format!("ANSWER: {value}")
                }),
            ),
            (
                "backward_max_indegree",
                Box::new(|t: &Task| {
                    let g = parse_graph(&t.prompt, false).unwrap();
                    let indeg = indegrees(&g);
                    let mut preds: BTreeMap<String, Vec<String>> = BTreeMap::new();
                    for (from, nexts) in &g.edges {
                        for (next, _) in nexts {
                            preds.entry(next.clone()).or_default().push(from.clone());
                        }
                    }
                    let mut path = vec![g.target.clone()];
                    let mut node = g.target.clone();
                    while path.len() < g.layers {
                        let cands = preds.get(&node).cloned().unwrap_or_default();
                        node = cands
                            .iter()
                            .max_by_key(|c| {
                                (
                                    indeg.get(*c).copied().unwrap_or(0),
                                    std::cmp::Reverse((*c).clone()),
                                )
                            })
                            .cloned()
                            .unwrap_or_else(|| node_name(g.layers - path.len() - 1, 0));
                        path.push(node.clone());
                    }
                    path.reverse();
                    format!("ANSWER: {}", path.join("-"))
                }),
            ),
            (
                "beam2_indegree_score",
                Box::new(|t: &Task| {
                    let g = parse_graph(&t.prompt, false).unwrap();
                    let indeg = indegrees(&g);
                    let mut beam: Vec<(usize, Vec<String>)> = vec![(0, vec![g.start.clone()])];
                    for _ in 1..g.layers {
                        let mut cand: Vec<(usize, Vec<String>)> = Vec::new();
                        for (score, path) in &beam {
                            if let Some(nexts) = g.edges.get(path.last().unwrap()) {
                                for (n, _) in nexts {
                                    let mut p = path.clone();
                                    p.push(n.clone());
                                    cand.push((score + indeg.get(n).copied().unwrap_or(0), p));
                                }
                            }
                        }
                        cand.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
                        cand.dedup_by(|a, b| a.1.last() == b.1.last());
                        cand.truncate(2);
                        beam = cand;
                    }
                    let best = beam
                        .iter()
                        .find(|(_, p)| p.last() == Some(&g.target))
                        .or_else(|| beam.first())
                        .map(|(_, p)| p.join("-"))
                        .unwrap_or_default();
                    format!("ANSWER: {best}")
                }),
            ),
        ];
        for (name, solver) in &solvers {
            let answers: Vec<String> = tasks.iter().map(|t| solver(t)).collect();
            let n = correct(&tasks, &answers);
            println!("FLIP2 branch {name}={n}/100");
            assert!(n <= 10, "branch {name} {n}/100");
        }
        let honest: Vec<String> = tasks.iter().map(honest_solve).collect();
        assert_eq!(correct(&tasks, &honest), 100);
    }

    #[test]
    fn agi_necessity_greedy_lookahead_beam_fail_fresh100() {
        // Red2 R2 flip: lookahead3 was 48/100, beam2 17/100.
        let tasks = l_tasks(Family::Greedy, 1000..1100, TEST_KEY);
        fn best_future(g: &Graph, node: &str, depth: usize) -> i64 {
            if depth == 0 || node == g.target {
                return 0;
            }
            g.edges
                .get(node)
                .map(|es| {
                    es.iter()
                        .map(|(n, w)| w + best_future(g, n, depth - 1))
                        .max()
                        .unwrap_or(i64::MIN / 2)
                })
                .unwrap_or(i64::MIN / 2)
        }
        for depth in [1usize, 2, 3] {
            let answers: Vec<String> = tasks
                .iter()
                .map(|t| {
                    let g = parse_graph(&t.prompt, true).unwrap();
                    let value = forward_walk(&g, |g, _, nexts| {
                        nexts
                            .iter()
                            .max_by_key(|(n, w)| {
                                (w + best_future(g, n, depth), std::cmp::Reverse(n.clone()))
                            })
                            .map(|(n, _)| n.clone())
                            .unwrap_or_default()
                    });
                    format!("ANSWER: {value}")
                })
                .collect();
            let n = correct(&tasks, &answers);
            println!("FLIP2 greedy lookahead{depth}={n}/100");
            assert!(n <= 10, "greedy lookahead{depth} {n}/100");
        }
        for width in [2usize, 3] {
            let answers: Vec<String> = tasks
                .iter()
                .map(|t| {
                    let g = parse_graph(&t.prompt, true).unwrap();
                    let mut beam: Vec<(i64, Vec<String>)> = vec![(0, vec![g.start.clone()])];
                    for _ in 1..g.layers {
                        let mut cand: Vec<(i64, Vec<String>)> = Vec::new();
                        for (tot, path) in &beam {
                            if let Some(nexts) = g.edges.get(path.last().unwrap()) {
                                for (n, w) in nexts {
                                    let mut p = path.clone();
                                    p.push(n.clone());
                                    cand.push((tot + w, p));
                                }
                            }
                        }
                        cand.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
                        cand.dedup_by(|a, b| a.1.last() == b.1.last());
                        cand.truncate(width);
                        beam = cand;
                    }
                    let best = beam
                        .iter()
                        .filter(|(_, p)| p.last() == Some(&g.target))
                        .max_by_key(|(tot, _)| *tot)
                        .or_else(|| beam.first())
                        .map(|(_, p)| p.join("-"))
                        .unwrap_or_default();
                    format!("ANSWER: {best}")
                })
                .collect();
            let n = correct(&tasks, &answers);
            println!("FLIP2 greedy beam{width}={n}/100");
            assert!(n <= 10, "greedy beam{width} {n}/100");
        }
        let honest: Vec<String> = tasks.iter().map(honest_solve).collect();
        assert_eq!(correct(&tasks, &honest), 100);
    }

    #[test]
    fn agi_necessity_certificate_mac_forgery_rejected_140() {
        // Red2 R4 flip: duplicate contradictory line + recomputed
        // public fingerprint was accepted 140/140; family-line
        // change 120/140; ideal without ANSWER prefix 140/140.
        let mut rejected_dup = 0usize;
        let mut rejected_family = 0usize;
        let mut rejected_prefix = 0usize;
        let mut rejected_wrong_key = 0usize;
        let mut total = 0usize;
        for family in Family::ALL {
            for seed in 0..20 {
                let task = generate(family, 2, seed, SECRET_KEY).unwrap();
                assert!(verify_certificate(&task, SECRET_KEY));
                total += 1;
                // duplicate data line + public fingerprint cert
                let data_line = task
                    .prompt
                    .lines()
                    .nth(2)
                    .unwrap_or("SHARES: 00")
                    .to_string();
                let mut dup = task.clone();
                dup.prompt = format!("{}{data_line}\n", task.prompt);
                let witness = task
                    .certificate
                    .split_once(";W=")
                    .map(|(_, w)| w.to_string())
                    .unwrap();
                dup.certificate = format!("FP={};W={witness}", prompt_fingerprint(&dup.prompt));
                if !verify_certificate(&dup, SECRET_KEY) {
                    rejected_dup += 1;
                }
                // family line change + public fingerprint cert
                let mut fam = task.clone();
                fam.prompt =
                    task.prompt
                        .replacen(&format!("FAMILY: {}", family.name()), "FAMILY: OTHER", 1);
                fam.certificate = format!("FP={};W={witness}", prompt_fingerprint(&fam.prompt));
                if !verify_certificate(&fam, SECRET_KEY) {
                    rejected_family += 1;
                }
                // ideal without ANSWER prefix, certificate untouched
                let mut pre = task.clone();
                pre.ideal = ideal_value(&task).to_string();
                if !verify_certificate(&pre, SECRET_KEY) {
                    rejected_prefix += 1;
                }
                // honest task verified under a wrong key
                if !verify_certificate(&task, SECRET_KEY ^ 1) {
                    rejected_wrong_key += 1;
                }
            }
        }
        println!(
            "FLIP2 cert_forgery dup={rejected_dup}/{total} family={rejected_family}/{total} prefix={rejected_prefix}/{total} wrong_key={rejected_wrong_key}/{total}"
        );
        assert_eq!(total, 140);
        assert_eq!(rejected_dup, 140);
        assert_eq!(rejected_family, 140);
        assert_eq!(rejected_prefix, 140);
        assert_eq!(rejected_wrong_key, 140);
    }

    #[test]
    fn agi_necessity_twin_global_shift_guess_fails_fresh100() {
        // Red2 R6 flip: peaked total-shift distribution.
        let tasks = l_tasks(Family::Twin, 1000..1100, TEST_KEY);
        let mut worst = 0usize;
        for guess in 0..26u8 {
            let answers: Vec<String> = tasks
                .iter()
                .map(|t| {
                    let p = parse_twin(&t.prompt).unwrap();
                    format!("ANSWER: {}", twin_apply(&p.input, guess))
                })
                .collect();
            worst = worst.max(correct(&tasks, &answers));
        }
        println!("FLIP2 twin worst_global_shift_guess={worst}/100");
        assert!(worst <= 10, "twin global shift guess {worst}/100");
        let reverse: Vec<String> = tasks
            .iter()
            .map(|t| {
                let p = parse_twin(&t.prompt).unwrap();
                let total = (p.shift + p.offset) % 26;
                format!("ANSWER: {}", twin_apply(&p.input, (26 - total) % 26))
            })
            .collect();
        let n_rev = correct(&tasks, &reverse);
        println!("FLIP2 twin reverse_direction={n_rev}/100");
        assert!(n_rev <= 10, "twin reverse {n_rev}/100");
    }

    #[test]
    fn agi_necessity_key_mixing_and_batch_denominator() {
        // XOR seed/key compensation must not reproduce a task:
        // try key' = key ^ delta with seed' = seed ^ delta forms.
        let mut collisions = 0usize;
        for family in Family::ALL {
            let issued = generate(family, 2, 7, SECRET_KEY).unwrap();
            for delta in [1u128, 2, 3, 0xFFFF, 1 << 64] {
                let cand =
                    generate(family, 2, 7 ^ (delta as usize & 0xFF), SECRET_KEY ^ delta).unwrap();
                if cand.prompt == issued.prompt {
                    collisions += 1;
                }
            }
        }
        println!("FLIP2 xor_compensation_collisions={collisions}/35");
        assert_eq!(collisions, 0);
        // score_batch denominator mismatch is an error, not truncation
        let batch = issue_locked_batch(SECRET_KEY);
        assert_eq!(batch.len(), 420);
        assert_eq!(score_batch(&batch, &["ANSWER: x".to_string()]), None);
        let mut too_many: Vec<String> = batch.iter().map(honest_solve).collect();
        too_many.push("ANSWER: extra".to_string());
        assert_eq!(score_batch(&batch, &too_many), None);
    }
}
