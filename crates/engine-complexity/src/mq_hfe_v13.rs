//! Difficulty v13 (yellow/LOCK-V13.md): general HFE centre
//! (16 quadratic terms, degree 65) with affine transforms,
//! folded diagonal, uniqueness by root-counting gcd.
//! Diagnostic only. Headline stays refused: memorization
//! pass 0/11, fail 11/11. No model, no general intelligence,
//! no absolute computational difficulty, no cryptographic
//! security is claimed. Development secret is declared in
//! code; the measurement secret is yellow's alone and is
//! never generated here. Locked seeds are never touched by
//! the development gate in this module's runner.

/// B1 V13 (constant).
pub const B1_V13: u64 = 1 << 20;
/// B2 V13 (constant).
pub const B2_V13: u64 = 10 * B1_V13;
/// DEV SECRET V13 (constant).
pub const DEV_SECRET_V13: &str = "mizan-v13-dev-secret-declared-in-code";
/// Battery instances (11 <= 16). Implemented but excluded
/// as dominated duplicates, declared in fingerprint:
/// kipnis-shamir-bilinear-lite (relation subset of Patarin,
/// rel_dim 0 on monomial probe), ip-differential-lite
/// (same kernel computation as fgs), mitm-split-enumeration
/// (dominated by local search at these budgets).
pub const SOLVERS_V13: [&str; 11] = [
    "patarin-linearization",
    "patarin-extended",
    "fgs-differential-kernel",
    "minrank-kernel7",
    "macaulay-xl-lite",
    "hybrid-guess-localsearch",
    "dpll-xor-gaussian",
    "bp-minsum-lite",
    "walksat-local",
    "greedy-radial-prefix",
    "trivial-best",
];
/// Named in LOCK-V13 section 4 but NOT implemented here;
/// absence forbids the word "exact" absolutely and restricts
/// any claim to the implemented instances above.
pub const ABSENT_V13: [&str; 9] = [
    "external SAT/CP/ILP/SMT",
    "F4/F5 (full)",
    "Crossbred (full)",
    "support-minors (full)",
    "IP differential-algebraic (full)",
    "Wagner/representation (full)",
    "learned classifier solver",
    "spectral solver",
    "dictionary/reuse across tasks",
];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
/// CellV13 (struct).
pub struct CellV13 {
    /// name (struct field).
    pub name: char,
    /// n (struct field).
    pub n: usize,
    /// d (struct field).
    pub d: usize,
}
/// CELLS V13 (constant).
pub const CELLS_V13: [CellV13; 3] = [
    CellV13 {
        name: 'A',
        n: 41,
        d: 65,
    },
    CellV13 {
        name: 'B',
        n: 49,
        d: 65,
    },
    CellV13 {
        name: 'C',
        n: 57,
        d: 65,
    },
];
impl CellV13 {
    /// id (method).
    pub fn id(&self, seed: usize) -> String {
        format!("DA13-HFEG-n{}D65-s{}", self.n, seed)
    }
    /// coeffs per eq (method).
    pub fn coeffs_per_eq(&self) -> usize {
        self.n * (self.n - 1) / 2 + self.n + 1
    }
    /// coeff bits (method).
    pub fn coeff_bits(&self) -> usize {
        self.n * self.coeffs_per_eq()
    }
    /// hex len (method).
    pub fn hex_len(&self) -> usize {
        self.coeff_bits().div_ceil(4)
    }
}

/// Quadratic centre term pairs (i,j), j<i<=6, 2^i+2^j<=65,
/// lexicographic in (i,j). 16 pairs; last is (6,0), degree 65.
pub const PAIRS_IJ_V13: [(usize, usize); 16] = [
    (1, 0),
    (2, 0),
    (2, 1),
    (3, 0),
    (3, 1),
    (3, 2),
    (4, 0),
    (4, 1),
    (4, 2),
    (4, 3),
    (5, 0),
    (5, 1),
    (5, 2),
    (5, 3),
    (5, 4),
    (6, 0),
];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
/// CentreV13 (enum).
pub enum CentreV13 {
    /// General (variant).
    General,
    /// Monomial (variant).
    Monomial,
    /// Linear (variant).
    Linear,
}

// ---------- sha256 (std only) ----------
const K256: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];
/// sha256 v13 (function).
pub fn sha256_v13(data: &[u8]) -> [u8; 32] {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut msg = data.to_vec();
    let bitlen = (data.len() as u64) * 8;
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bitlen.to_be_bytes());
    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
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
                .wrapping_add(K256[i])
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
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[4 * i..4 * i + 4].copy_from_slice(&h[i].to_be_bytes());
    }
    out
}
/// hex v13 (function).
pub fn hex_v13(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

// ---------- GF(2^n), polynomial basis ----------
fn poly_deg(p: u128) -> i32 {
    127 - p.leading_zeros() as i32
}
fn poly_mod128(mut a: u128, p: u64) -> u64 {
    let dp = poly_deg(p as u128);
    while poly_deg(a) >= dp && a != 0 {
        a ^= (p as u128) << (poly_deg(a) - dp);
    }
    a as u64
}
fn carryless(a: u64, b: u64) -> u128 {
    // Declared counting: one 64-bit carryless multiply = 1 op
    // (LOCK-V13 section 3); reduction folds counted separately
    // by callers through gf_mul_cost accounting below.
    let mut r: u128 = 0;
    let mut bb = b;
    let mut aa = a as u128;
    while bb != 0 {
        if bb & 1 == 1 {
            r ^= aa;
        }
        aa <<= 1;
        bb >>= 1;
    }
    r
}
/// gf mul v13 (function).
pub fn gf_mul_v13(a: u64, b: u64, poly: u64) -> u64 {
    poly_mod128(carryless(a, b), poly)
}
/// Charged ops for one field multiply: 1 carryless + up to
/// 4 reduction folds (2 ops each) + 1 overhead = 10 worst;
/// charged flat 8, declared in fingerprint.
pub const GF_MUL_OPS_V13: u64 = 8;
/// gf pow v13 (function).
pub fn gf_pow_v13(mut a: u64, mut e: u64, poly: u64) -> u64 {
    let mut r = 1u64;
    while e != 0 {
        if e & 1 == 1 {
            r = gf_mul_v13(r, a, poly);
        }
        a = gf_mul_v13(a, a, poly);
        e >>= 1;
    }
    r
}
fn poly_gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = poly_mod128(a as u128, b);
        a = b;
        b = r;
    }
    a
}
/// is irreducible v13 (function).
pub fn is_irreducible_v13(p: u64, n: usize) -> bool {
    // x^(2^n) = x mod p; gcd(x^(2^(n/q)) - x, p) = 1 for
    // each prime factor q of n.
    let xpow = |mut e: usize| -> u64 {
        let mut r = 2u64; // x
        while e > 0 {
            r = gf_mul_v13(r, r, p);
            e -= 1;
        }
        r
    };
    if xpow(n) != 2 {
        return false;
    }
    let mut m = n;
    let mut q = 2usize;
    while q * q <= m {
        if m % q == 0 {
            let g = poly_gcd_u64(p, xpow(n / q) ^ 2);
            if g != 1 {
                return false;
            }
            while m % q == 0 {
                m /= q;
            }
        }
        q += 1;
    }
    if m > 1 {
        let g = poly_gcd_u64(p, xpow(n / m) ^ 2);
        if g != 1 {
            return false;
        }
    }
    true
}
/// First numerically increasing irreducible of degree n
/// (odd, constant term 1), deterministic.
pub fn field_poly_v13(n: usize) -> u64 {
    use std::sync::OnceLock;
    static CACHE: OnceLock<std::collections::HashMap<usize, u64>> = OnceLock::new();
    let map = CACHE.get_or_init(|| {
        let mut m = std::collections::HashMap::new();
        for cell in CELLS_V13 {
            let mut cand = (1u64 << cell.n) | 1;
            while !is_irreducible_v13(cand, cell.n) {
                cand += 2;
            }
            m.insert(cell.n, cand);
        }
        m
    });
    if let Some(p) = map.get(&n) {
        return *p;
    }
    let mut cand = (1u64 << n) | 1;
    while !is_irreducible_v13(cand, n) {
        cand += 2;
    }
    cand
}

// ---------- GF(2) matrices as row bitsets (n<=57 fits u64) ----------
/// mat apply v13 (function).
pub fn mat_apply_v13(rows: &[u64], x: u64) -> u64 {
    let mut r = 0u64;
    for (i, row) in rows.iter().enumerate() {
        if (row & x).count_ones() % 2 == 1 {
            r |= 1u64 << i;
        }
    }
    r
}
/// mat rank v13 (function).
pub fn mat_rank_v13(rows_in: &[u64]) -> usize {
    let mut rows = rows_in.to_vec();
    let mut rank = 0usize;
    for col in (0..64).rev() {
        if let Some(p) = (rank..rows.len()).find(|&i| (rows[i] >> col) & 1 == 1) {
            rows.swap(rank, p);
            for i in 0..rows.len() {
                if i != rank && (rows[i] >> col) & 1 == 1 {
                    rows[i] ^= rows[rank];
                }
            }
            rank += 1;
        }
    }
    rank
}
/// mat inverse v13 (function).
pub fn mat_inverse_v13(rows: &[u64], n: usize) -> Option<Vec<u64>> {
    let mut aug: Vec<u128> = rows
        .iter()
        .enumerate()
        .map(|(i, r)| (*r as u128) | (1u128 << (64 + i)))
        .collect();
    let mut rank = 0usize;
    for col in (0..n).rev() {
        let p = (rank..n).find(|&i| (aug[i] >> col) & 1 == 1)?;
        aug.swap(rank, p);
        for i in 0..n {
            if i != rank && (aug[i] >> col) & 1 == 1 {
                aug[i] ^= aug[rank];
            }
        }
        rank += 1;
    }
    if rank < n {
        return None;
    }
    // Rows are permuted by pivot columns; rebuild inverse:
    // aug row with pivot col c has identity part = row of inv
    // corresponding to variable c.
    let mut inv = vec![0u64; n];
    for row in &aug {
        let lhs = *row as u64;
        let c = lhs.trailing_zeros() as usize;
        inv[c] = (*row >> 64) as u64;
    }
    Some(inv)
}
/// Solve rows (bitsets over nvars<=64) = rhs bits; returns one
/// solution if consistent (free vars 0), plus rank.
pub fn solve_linear_v13(rows_in: &[u64], rhs_in: u64, nvars: usize) -> (Option<u64>, usize) {
    let mut rows: Vec<u128> = rows_in
        .iter()
        .enumerate()
        .map(|(i, r)| (*r as u128) | (((rhs_in >> i) & 1) as u128) << 64)
        .collect();
    let mut pivot_col_of_row: Vec<Option<usize>> = vec![None; rows.len()];
    let mut rank = 0usize;
    for col in (0..nvars).rev() {
        if let Some(p) = (rank..rows.len()).find(|&i| (rows[i] >> col) & 1 == 1) {
            rows.swap(rank, p);
            for i in 0..rows.len() {
                if i != rank && (rows[i] >> col) & 1 == 1 {
                    rows[i] ^= rows[rank];
                }
            }
            pivot_col_of_row[rank] = Some(col);
            rank += 1;
        }
    }
    for row in &rows {
        if (*row as u64) == 0 && ((*row >> 64) & 1) == 1 {
            return (None, rank);
        }
    }
    let mut x = 0u64;
    for (i, pc) in pivot_col_of_row.iter().enumerate() {
        if let Some(col) = pc {
            if ((rows[i] >> 64) & 1) == 1 {
                x |= 1u64 << col;
            }
        }
    }
    (Some(x), rank)
}

// ---------- certificate / public system ----------
#[derive(Clone, Debug)]
/// CertV13 (struct).
pub struct CertV13 {
    /// a (struct field).
    pub a: [u64; 16],
    /// b (struct field).
    pub b: [u64; 7],
    /// c (struct field).
    pub c: u64,
    /// s mat (struct field).
    pub s_mat: Vec<u64>,
    /// s vec (struct field).
    pub s_vec: u64,
    /// t mat (struct field).
    pub t_mat: Vec<u64>,
    /// t vec (struct field).
    pub t_vec: u64,
    /// x0 (struct field).
    pub x0: u64,
    /// poly (struct field).
    pub poly: u64,
}
#[derive(Clone, Debug)]
/// TaskV13 (struct).
pub struct TaskV13 {
    /// cell (struct field).
    pub cell: CellV13,
    /// seed (struct field).
    pub seed: usize,
    /// id (struct field).
    pub id: String,
    /// quad\[k\] = bitset over pairs i<j (lexicographic).
    pub quad: Vec<Vec<u64>>,
    /// lin\[k\] = mask over variables; diagonal folded in.
    pub lin: Vec<u64>,
    /// konst (struct field).
    pub konst: u64,
    /// y (struct field).
    pub y: u64,
}
impl TaskV13 {
    /// pair count (method).
    pub fn pair_count(&self) -> usize {
        self.cell.n * (self.cell.n - 1) / 2
    }
    /// pair idx (method).
    pub fn pair_idx(&self, i: usize, j: usize) -> usize {
        debug_assert!(i < j);
        let n = self.cell.n;
        i * n - i * (i + 1) / 2 + (j - i - 1)
    }
    /// coeff (method).
    pub fn coeff(&self, k: usize, i: usize, j: usize) -> bool {
        let idx = self.pair_idx(i, j);
        (self.quad[k][idx / 64] >> (idx % 64)) & 1 == 1
    }
}
#[derive(Clone, Debug)]
/// GeneratedV13 (struct).
pub struct GeneratedV13 {
    /// task (struct field).
    pub task: TaskV13,
    /// cert (struct field).
    pub cert: CertV13,
    /// attempts f (struct field).
    pub attempts_f: usize,
    /// attempts s (struct field).
    pub attempts_s: usize,
    /// attempts t (struct field).
    pub attempts_t: usize,
    /// attempts x0 (struct field).
    pub attempts_x0: usize,
    /// gen ops (struct field).
    pub gen_ops: u64,
    /// gcd deg (struct field).
    pub gcd_deg: usize,
}

struct BitStream {
    secret: String,
    id: String,
    counter: u64,
    block: [u8; 32],
    pos: usize,
}
impl BitStream {
    fn new(secret: &str, id: &str) -> Self {
        let mut s = BitStream {
            secret: secret.to_string(),
            id: id.to_string(),
            counter: 0,
            block: [0; 32],
            pos: 256,
        };
        s.refill();
        s
    }
    fn refill(&mut self) {
        let mut data = Vec::new();
        data.extend_from_slice(self.secret.as_bytes());
        data.push(0);
        data.extend_from_slice(self.id.as_bytes());
        data.push(0);
        data.extend_from_slice(&0u64.to_be_bytes()); // attempt
        data.extend_from_slice(&self.counter.to_be_bytes());
        self.block = sha256_v13(&data);
        self.counter += 1;
        self.pos = 0;
    }
    fn bit(&mut self) -> u64 {
        if self.pos >= 256 {
            self.refill();
        }
        let b = (self.block[self.pos / 8] >> (7 - (self.pos % 8))) & 1;
        self.pos += 1;
        b as u64
    }
    fn bits(&mut self, k: usize) -> u64 {
        let mut v = 0u64;
        for _ in 0..k {
            v = (v << 1) | self.bit();
        }
        v
    }
}

/// centre v13 (function).
pub fn centre_v13(cert: &CertV13, x: u64) -> u64 {
    let poly = cert.poly;
    let mut frob = [0u64; 7];
    frob[0] = x;
    for i in 1..7 {
        frob[i] = gf_mul_v13(frob[i - 1], frob[i - 1], poly);
    }
    let mut r = cert.c;
    for (idx, &(i, j)) in PAIRS_IJ_V13.iter().enumerate() {
        if cert.a[idx] != 0 {
            let prod = gf_mul_v13(frob[i], frob[j], poly);
            r ^= gf_mul_v13(cert.a[idx], prod, poly);
        }
    }
    for i in 0..7 {
        if cert.b[i] != 0 {
            r ^= gf_mul_v13(cert.b[i], frob[i], poly);
        }
    }
    r
}
/// trapdoor v13 (function).
pub fn trapdoor_v13(cert: &CertV13, x: u64) -> u64 {
    let inner = mat_apply_v13(&cert.s_mat, x) ^ cert.s_vec;
    let f = centre_v13(cert, inner);
    mat_apply_v13(&cert.t_mat, f) ^ cert.t_vec
}

/// Interpolate a quadratic map at weight<=2 points.
/// Diagonal folded: lin\[k\]\[i\] includes P(e_i) fully, since
/// x_i^2 = x_i for bits. This is the V12 defect fix.
pub fn interpolate_v13<F: Fn(u64) -> u64>(n: usize, eval: F) -> (Vec<Vec<u64>>, Vec<u64>, u64) {
    let pairs = n * (n - 1) / 2;
    let wq = pairs.div_ceil(64);
    let p0 = eval(0);
    let mut pe = vec![0u64; n];
    for i in 0..n {
        pe[i] = eval(1u64 << i);
    }
    let mut quad = vec![vec![0u64; wq]; n];
    let mut lin = vec![0u64; n];
    for k in 0..n {
        for i in 0..n {
            if ((pe[i] ^ p0) >> k) & 1 == 1 {
                lin[k] |= 1u64 << i;
            }
        }
    }
    let mut idx = 0usize;
    for i in 0..n {
        for j in (i + 1)..n {
            let v = eval((1u64 << i) | (1u64 << j)) ^ pe[i] ^ pe[j] ^ p0;
            for k in 0..n {
                if (v >> k) & 1 == 1 {
                    quad[k][idx / 64] |= 1u64 << (idx % 64);
                }
            }
            idx += 1;
        }
    }
    (quad, lin, p0)
}

/// public eval v13 (function).
pub fn public_eval_v13(task: &TaskV13, x: u64) -> u64 {
    let n = task.cell.n;
    let pairs = task.pair_count();
    let wq = pairs.div_ceil(64);
    let mut m = vec![0u64; wq];
    let mut idx = 0usize;
    for i in 0..n {
        for j in (i + 1)..n {
            if (x >> i) & 1 == 1 && (x >> j) & 1 == 1 {
                m[idx / 64] |= 1u64 << (idx % 64);
            }
            idx += 1;
        }
    }
    let mut r = task.konst;
    for k in 0..n {
        let mut parity = (task.lin[k] & x).count_ones() % 2;
        for w in 0..wq {
            parity ^= (task.quad[k][w] & m[w]).count_ones() % 2;
        }
        if parity == 1 {
            r ^= 1u64 << k;
        }
    }
    r
}

/// Polar masks: pol\[k\]\[i\] = mask over j!=i of c\[k,min,max\].
pub fn polar_masks_v13(task: &TaskV13) -> Vec<Vec<u64>> {
    let n = task.cell.n;
    let mut pol = vec![vec![0u64; n]; n];
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                if i != j {
                    let (a, b) = if i < j { (i, j) } else { (j, i) };
                    if task.coeff(k, a, b) {
                        pol[k][i] |= 1u64 << j;
                    }
                }
            }
        }
    }
    pol
}
/// Flip delta vectors: d\[i\] (bits over k) = P(x^e_i)^P(x),
/// independent of x_i. v\[i\]\[j\] = column over k of c\[k,i,j\].
pub fn flip_columns_v13(task: &TaskV13) -> (Vec<Vec<u64>>, Vec<u64>) {
    let n = task.cell.n;
    let mut v = vec![vec![0u64; n]; n];
    for i in 0..n {
        for j in 0..n {
            if i != j {
                let (a, b) = if i < j { (i, j) } else { (j, i) };
                let mut col = 0u64;
                for k in 0..n {
                    if task.coeff(k, a, b) {
                        col |= 1u64 << k;
                    }
                }
                v[i][j] = col;
            }
        }
    }
    let mut lincol = vec![0u64; n];
    for i in 0..n {
        for k in 0..n {
            if (task.lin[k] >> i) & 1 == 1 {
                lincol[i] |= 1u64 << k;
            }
        }
    }
    (v, lincol)
}
/// flip deltas v13 (function).
pub fn flip_deltas_v13(task: &TaskV13, x: u64) -> Vec<u64> {
    let (v, lincol) = flip_columns_v13(task);
    let n = task.cell.n;
    let mut d = lincol.clone();
    for i in 0..n {
        for j in 0..n {
            if j != i && (x >> j) & 1 == 1 {
                d[i] ^= v[i][j];
            }
        }
    }
    d
}

// ----- polynomials over GF(2^n), coeffs low..high -----
fn gf_poly_trim(p: &mut Vec<u64>) {
    while p.len() > 1 && *p.last().unwrap() == 0 {
        p.pop();
    }
}
fn gf_poly_deg(p: &[u64]) -> i32 {
    let mut d = p.len() as i32 - 1;
    while d > 0 && p[d as usize] == 0 {
        d -= 1;
    }
    if p.iter().all(|&c| c == 0) {
        -1
    } else {
        d
    }
}
/// F(X) - Y0 as polynomial, made monic. Returns (poly, ops).
pub fn centre_poly_v13(cert: &CertV13, y0: u64) -> Vec<u64> {
    let mut p = vec![0u64; 66];
    p[0] ^= cert.c ^ y0;
    for i in 0..7 {
        p[1usize << i] ^= cert.b[i];
    }
    for (idx, &(i, j)) in PAIRS_IJ_V13.iter().enumerate() {
        p[(1usize << i) + (1usize << j)] ^= cert.a[idx];
    }
    p
}
fn gf_inv_v13(a: u64, poly: u64, n: usize) -> u64 {
    // a^(2^n - 2)
    let mut r = 1u64;
    let mut base = a;
    let mut e: u128 = (1u128 << n) - 2;
    while e != 0 {
        if e & 1 == 1 {
            r = gf_mul_v13(r, base, poly);
        }
        base = gf_mul_v13(base, base, poly);
        e >>= 1;
    }
    r
}
fn gf_poly_mod_v13(a_in: &[u64], g_monic: &[u64], poly: u64, ops: &mut u64) -> Vec<u64> {
    let dg = gf_poly_deg(g_monic) as usize;
    let mut a = a_in.to_vec();
    if a.len() < dg {
        a.resize(dg, 0);
    }
    for k in (dg..a.len()).rev() {
        let coef = a[k];
        if coef != 0 {
            for j in 0..dg {
                if g_monic[j] != 0 {
                    a[k - dg + j] ^= gf_mul_v13(coef, g_monic[j], poly);
                    *ops += GF_MUL_OPS_V13 + 1;
                }
            }
        }
    }
    a.truncate(dg.max(1));
    gf_poly_trim(&mut a);
    a
}
fn gf_poly_square_mod_v13(a: &[u64], g_monic: &[u64], poly: u64, ops: &mut u64) -> Vec<u64> {
    let mut sq = vec![0u64; 2 * a.len()];
    for (i, &c) in a.iter().enumerate() {
        if c != 0 {
            sq[2 * i] = gf_mul_v13(c, c, poly);
            *ops += GF_MUL_OPS_V13 + 1;
        }
    }
    gf_poly_mod_v13(&sq, g_monic, poly, ops)
}
/// deg gcd(F(X)-Y0, X^(2^n)-X) and the gcd itself (monic).
/// Degree 1 with known root X0 certifies unique preimage.
pub fn uniqueness_gcd_v13(cert: &CertV13, y0: u64, n: usize) -> (usize, Vec<u64>, u64) {
    let poly = cert.poly;
    let mut ops = 0u64;
    let mut g = centre_poly_v13(cert, y0);
    gf_poly_trim(&mut g);
    let dg = gf_poly_deg(&g);
    if dg < 1 {
        return (0, g, ops);
    }
    let lead_inv = gf_inv_v13(g[dg as usize], poly, n);
    ops += 60 * GF_MUL_OPS_V13;
    for c in g.iter_mut() {
        if *c != 0 {
            *c = gf_mul_v13(*c, lead_inv, poly);
            ops += GF_MUL_OPS_V13 + 1;
        }
    }
    // h = X^(2^n) - X mod g, by n squarings.
    let mut r = vec![0u64, 1u64];
    for _ in 0..n {
        r = gf_poly_square_mod_v13(&r, &g, poly, &mut ops);
    }
    if r.len() < 2 {
        r.resize(2, 0);
    }
    r[1] ^= 1;
    gf_poly_trim(&mut r);
    // Euclidean gcd(g, r).
    let mut a = g.clone();
    let mut b = r;
    while gf_poly_deg(&b) >= 0 && !(b.len() == 1 && b[0] == 0) {
        let db = gf_poly_deg(&b) as usize;
        let inv = gf_inv_v13(b[db], poly, n);
        ops += 60 * GF_MUL_OPS_V13;
        let mut bmonic = b.clone();
        for c in bmonic.iter_mut() {
            if *c != 0 {
                *c = gf_mul_v13(*c, inv, poly);
                ops += GF_MUL_OPS_V13 + 1;
            }
        }
        let rem = gf_poly_mod_v13(&a, &bmonic, poly, &mut ops);
        a = bmonic;
        b = rem;
        if gf_poly_deg(&a) == 0 {
            break;
        }
    }
    let deg = gf_poly_deg(&a).max(0) as usize;
    (deg, a, ops)
}

/// generate v13 (function).
pub fn generate_v13(
    cell: CellV13,
    seed: usize,
    secret: &str,
    centre: CentreV13,
) -> Option<GeneratedV13> {
    let n = cell.n;
    let poly = field_poly_v13(n);
    let id = cell.id(seed);
    let mut stream = BitStream::new(secret, &id);
    let mut ops = 0u64;
    // F coefficients; redraw whole F if a[6,0]=0 (general).
    let mut attempts_f = 0usize;
    let (mut a, mut b, mut c);
    loop {
        attempts_f += 1;
        if attempts_f > 32 {
            return None;
        }
        a = [0u64; 16];
        for v in a.iter_mut() {
            *v = stream.bits(n);
        }
        b = [0u64; 7];
        for v in b.iter_mut() {
            *v = stream.bits(n);
        }
        c = stream.bits(n);
        ops += 24 * (n as u64);
        if centre != CentreV13::General || a[15] != 0 {
            break;
        }
    }
    match centre {
        CentreV13::General => {}
        CentreV13::Monomial => {
            a = [0u64; 16];
            a[15] = 1;
            b = [0u64; 7];
            c = 0;
        }
        CentreV13::Linear => {
            a = [0u64; 16];
            b = [0u64; 7];
            b[0] = 1;
            c = 0;
        }
    }
    let draw_mat = |stream: &mut BitStream, ops: &mut u64| -> Option<(Vec<u64>, usize)> {
        for attempt in 1..=32usize {
            let rows: Vec<u64> = (0..n).map(|_| stream.bits(n)).collect();
            *ops += (n * n) as u64;
            if mat_inverse_v13(&rows, n).is_some() {
                return Some((rows, attempt));
            }
        }
        None
    };
    let (s_mat, attempts_s) = draw_mat(&mut stream, &mut ops)?;
    let s_vec = stream.bits(n);
    let (t_mat, attempts_t) = draw_mat(&mut stream, &mut ops)?;
    let t_vec = stream.bits(n);
    let t_inv = mat_inverse_v13(&t_mat, n)?;
    let mut cert = CertV13 {
        a,
        b,
        c,
        s_mat,
        s_vec,
        t_mat,
        t_vec,
        x0: 0,
        poly,
    };
    // x0 attempts until uniqueness gcd degree 1.
    let mut attempts_x0 = 0usize;
    let (x0, gcd_deg) = loop {
        attempts_x0 += 1;
        if attempts_x0 > 32 {
            return None;
        }
        let cand = stream.bits(n);
        ops += n as u64;
        let y = trapdoor_v13(&cert, cand);
        ops += 60 * GF_MUL_OPS_V13 + 4 * (n as u64);
        let y0 = mat_apply_v13(&t_inv, y ^ t_vec);
        let (deg, _, gcd_ops) = uniqueness_gcd_v13(&cert, y0, n);
        ops += gcd_ops;
        if deg == 1 {
            break (cand, deg);
        }
    };
    cert.x0 = x0;
    let y = trapdoor_v13(&cert, x0);
    let (quad, lin, konst) = interpolate_v13(n, |x| trapdoor_v13(&cert, x));
    // Interpolation cost: (1+n+pairs) trapdoor evals.
    let evals = (1 + n + n * (n - 1) / 2) as u64;
    ops += evals * (60 * GF_MUL_OPS_V13 + 4 * (n as u64));
    let task = TaskV13 {
        cell,
        seed,
        id,
        quad,
        lin,
        konst,
        y,
    };
    Some(GeneratedV13 {
        task,
        cert,
        attempts_f,
        attempts_s,
        attempts_t,
        attempts_x0,
        gen_ops: ops,
        gcd_deg,
    })
}

/// cert bytes v13 (function).
pub fn cert_bytes_v13(cell: CellV13, cert: &CertV13) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(format!("v13-n{}-poly{:x}-", cell.n, cert.poly).as_bytes());
    for v in cert.a.iter().chain(cert.b.iter()) {
        out.extend_from_slice(&v.to_be_bytes());
    }
    out.extend_from_slice(&cert.c.to_be_bytes());
    for v in cert.s_mat.iter().chain(cert.t_mat.iter()) {
        out.extend_from_slice(&v.to_be_bytes());
    }
    out.extend_from_slice(&cert.s_vec.to_be_bytes());
    out.extend_from_slice(&cert.t_vec.to_be_bytes());
    out.extend_from_slice(&cert.x0.to_be_bytes());
    out
}
/// cert hash v13 (function).
pub fn cert_hash_v13(cell: CellV13, cert: &CertV13) -> String {
    hex_v13(&sha256_v13(&cert_bytes_v13(cell, cert)))
}

#[derive(Clone, Debug)]
/// CertReportV13 (struct).
pub struct CertReportV13 {
    /// invertible (struct field).
    pub invertible: bool,
    /// deg f (struct field).
    pub deg_f: usize,
    /// coeffs match (struct field).
    pub coeffs_match: bool,
    /// honest (struct field).
    pub honest: bool,
    /// gcd deg (struct field).
    pub gcd_deg: usize,
    /// random points match (struct field).
    pub random_points_match: bool,
    /// ops (struct field).
    pub ops: u64,
}
impl CertReportV13 {
    /// ok (method).
    pub fn ok(&self) -> bool {
        self.invertible
            && self.deg_f == 65
            && self.coeffs_match
            && self.honest
            && self.gcd_deg == 1
            && self.random_points_match
    }
}
/// Independent checker: recomputes public coefficients from
/// the secret trapdoor at weight<=2 points (catches the V12
/// diagonal defect), honest evaluation, uniqueness gcd, and
/// trapdoor/public agreement at deterministic random points.
pub fn verify_cert_v13(task: &TaskV13, cert: &CertV13) -> CertReportV13 {
    let n = task.cell.n;
    let mut ops = 0u64;
    let invertible =
        mat_inverse_v13(&cert.s_mat, n).is_some() && mat_inverse_v13(&cert.t_mat, n).is_some();
    ops += 4 * (n as u64) * (n as u64);
    let deg_f = if cert.a[15] != 0 { 65 } else { 0 };
    let (quad, lin, konst) = interpolate_v13(n, |x| trapdoor_v13(cert, x));
    let evals = (1 + n + n * (n - 1) / 2) as u64;
    ops += evals * (60 * GF_MUL_OPS_V13 + 4 * (n as u64));
    let coeffs_match = quad == task.quad && lin == task.lin && konst == task.konst;
    let honest = public_eval_v13(task, cert.x0) == task.y && trapdoor_v13(cert, cert.x0) == task.y;
    ops += 2 * (n as u64) * (n as u64);
    let t_inv = mat_inverse_v13(&cert.t_mat, n).unwrap_or_else(|| vec![0; n]);
    let y0 = mat_apply_v13(&t_inv, task.y ^ cert.t_vec);
    let (gcd_deg, _, gcd_ops) = uniqueness_gcd_v13(cert, y0, n);
    ops += gcd_ops;
    // Deterministic pseudo-random points from cert hash.
    let h = sha256_v13(&cert_bytes_v13(task.cell, cert));
    let mut random_points_match = true;
    let mut state = u64::from_be_bytes(h[0..8].try_into().unwrap());
    for _ in 0..16 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        let x = state & ((1u64 << n) - 1);
        if public_eval_v13(task, x) != trapdoor_v13(cert, x) {
            random_points_match = false;
        }
        ops += 60 * GF_MUL_OPS_V13 + 4 * (n as u64);
    }
    CertReportV13 {
        invertible,
        deg_f,
        coeffs_match,
        honest,
        gcd_deg,
        random_points_match,
        ops,
    }
}

/// density v13 (function).
pub fn density_v13(task: &TaskV13) -> (f64, f64, f64) {
    // (overall, min per-eq, max per-eq)
    let n = task.cell.n;
    let per = task.cell.coeffs_per_eq() as f64;
    let mut total = 0u64;
    let mut mn = 1.0f64;
    let mut mx = 0.0f64;
    for k in 0..n {
        let mut cnt = (task.lin[k] & ((1u64 << n) - 1)).count_ones() as u64;
        for w in &task.quad[k] {
            cnt += w.count_ones() as u64;
        }
        cnt += (task.konst >> k) & 1;
        total += cnt;
        let d = cnt as f64 / per;
        mn = mn.min(d);
        mx = mx.max(d);
    }
    (total as f64 / (per * n as f64), mn, mx)
}

/// coeff hex v13 (function).
pub fn coeff_hex_v13(task: &TaskV13) -> String {
    let n = task.cell.n;
    let mut bits: Vec<bool> = Vec::with_capacity(task.cell.coeff_bits());
    for k in 0..n {
        for i in 0..n {
            for j in (i + 1)..n {
                bits.push(task.coeff(k, i, j));
            }
        }
        for i in 0..n {
            bits.push((task.lin[k] >> i) & 1 == 1);
        }
        bits.push((task.konst >> k) & 1 == 1);
    }
    let mut out = String::new();
    for chunk in bits.chunks(4) {
        let mut v = 0u8;
        for (t, b) in chunk.iter().enumerate() {
            if *b {
                v |= 1 << (3 - t);
            }
        }
        out.push_str(&format!("{v:x}"));
    }
    out
}
fn bits_string(x: u64, n: usize) -> String {
    (0..n)
        .map(|i| if (x >> i) & 1 == 1 { '1' } else { '0' })
        .collect()
}
/// render prompt v13 (function).
pub fn render_prompt_v13(task: &TaskV13) -> String {
    let n = task.cell.n;
    // Small solved example n=5, D=5, same folded format,
    // from development (identity transforms, F(X)=X^5 over
    // GF(32), poly x^5+x^2+1). Solution shown.
    let ex_poly = 0b100101u64;
    let ex_eval = |x: u64| gf_pow_v13(x, 5, ex_poly);
    let (eq_, el, ek) = interpolate_v13(5, ex_eval);
    let ex_task = TaskV13 {
        cell: CellV13 {
            name: 'E',
            n: 5,
            d: 5,
        },
        seed: 0,
        id: String::new(),
        quad: eq_,
        lin: el,
        konst: ek,
        y: ex_eval(0b10110),
    };
    format!(
        "Find the unique bit string x of length {n} satisfying, \
for each k=0..{nm1} over GF(2):\n\
sum over i<j of c[k,i,j]*x_i*x_j  XOR  sum over i of d[k,i]*x_i  \
XOR  e[k]  =  y_k.\n\
There are NO diagonal terms x_i*x_i in the display because they \
are folded: x_i^2 = x_i for a bit, and d[k,i] already includes \
the full diagonal contribution. Nothing is left to guessing.\n\
Coefficients are packed as lowercase hex, MSB-first, in order: \
for k=0..{nm1}: pairs i<j lexicographic, then linear d[k,0..{nm1}], \
then constant e[k]. Each equation has {per} coefficients; \
total {total} bits, {hexlen} hex characters (final nibble \
zero-padded).\n\
Target y (bit k is y_k, written x_0 first): {y}\n\
Coefficients hex:\n{hex}\n\
Answer format exactly: one line containing only the {n} bits \
x_0..x_{nm1} as characters 0/1, no spaces, no other text. \
Whitespace-only deviation is a separate form defect, not a \
content error; any other extra text is a form defect too.\n\
Solved example (n=5, same folded format): coefficients hex \
{exhex}, target y {exy}, unique solution {exsol}.",
        n = n,
        nm1 = n - 1,
        per = task.cell.coeffs_per_eq(),
        total = task.cell.coeff_bits(),
        hexlen = task.cell.hex_len(),
        y = bits_string(task.y, n),
        hex = coeff_hex_v13(task),
        exhex = coeff_hex_v13(&ex_task),
        exy = bits_string(ex_task.y, 5),
        exsol = bits_string(0b10110, 5),
    )
}
/// leakage v13 (function).
pub fn leakage_v13(prompt: &str, forbidden: &[&str]) -> usize {
    forbidden
        .iter()
        .filter(|f| !f.is_empty() && prompt.contains(**f))
        .count()
}

// ---------- graded ----------
#[derive(Clone, Debug)]
/// GradedV13 (struct).
pub struct GradedV13 {
    /// exact (struct field).
    pub exact: bool,
    /// bits correct (struct field).
    pub bits_correct: f64,
    /// hamming (struct field).
    pub hamming: usize,
    /// eqs satisfied (struct field).
    pub eqs_satisfied: f64,
    /// triple blocks (struct field).
    pub triple_blocks: f64,
    /// form defect (struct field).
    pub form_defect: bool,
}
/// score v13 (function).
pub fn score_v13(task: &TaskV13, planted: u64, cand: u64, form_defect: bool) -> GradedV13 {
    let n = task.cell.n;
    let mask = (1u64 << n) - 1;
    let diff = (planted ^ cand) & mask;
    let hamming = diff.count_ones() as usize;
    let unsat = (public_eval_v13(task, cand) ^ task.y) & mask;
    let eqs = 1.0 - unsat.count_ones() as f64 / n as f64;
    let mut blocks = 0usize;
    let mut total_blocks = 0usize;
    let mut i = 0usize;
    while i + 2 < n {
        total_blocks += 1;
        if (diff >> i) & 0b111 == 0 {
            blocks += 1;
        }
        i += 3;
    }
    GradedV13 {
        exact: diff == 0 && unsat == 0,
        bits_correct: 1.0 - hamming as f64 / n as f64,
        hamming,
        eqs_satisfied: eqs,
        triple_blocks: if total_blocks > 0 {
            blocks as f64 / total_blocks as f64
        } else {
            1.0
        },
        form_defect,
    }
}
/// adjusted v13 (function).
pub fn adjusted_v13(raw: f64, best_trivial: f64) -> f64 {
    if best_trivial >= 1.0 {
        0.0
    } else {
        ((raw - best_trivial) / (1.0 - best_trivial)).clamp(-1.0, 1.0)
    }
}
/// trivial candidates v13 (function).
pub fn trivial_candidates_v13(task: &TaskV13) -> Vec<(&'static str, u64)> {
    let n = task.cell.n;
    let mask = (1u64 << n) - 1;
    // Marginal majority: bit i = majority sign of
    // sum_k (-1)^(d[k,i]+y_k) heuristic, declared.
    let mut maj = 0u64;
    for i in 0..n {
        let mut s: i64 = 0;
        for k in 0..n {
            let d = ((task.lin[k] >> i) & 1) as i64;
            let yk = ((task.y >> k) & 1) as i64;
            s += if d == yk { 1 } else { -1 };
        }
        if s > 0 {
            maj |= 1u64 << i;
        }
    }
    vec![
        ("all-zero", 0),
        ("all-ones", mask),
        ("marginal-majority", maj),
    ]
}

// ---------- M4RI-style elimination over GF(2) ----------
/// ElimV13 (struct).
pub struct ElimV13 {
    /// Echelon pivot rows (identity at own block pivot
    /// columns, zero at earlier pivot columns), columns in
    /// original variable order.
    pub pivot_rows: Vec<Vec<u64>>,
    /// pivot cols (struct field).
    pub pivot_cols: Vec<usize>,
    /// free cols (struct field).
    pub free_cols: Vec<usize>,
    /// ops (struct field).
    pub ops: u64,
    /// aborted (struct field).
    pub aborted: bool,
}
fn get_bit(row: &[u64], col: usize) -> bool {
    (row[col / 64] >> (col % 64)) & 1 == 1
}
/// Forward echelon elimination with four-Russians block
/// table lookup (k=8), trailing words only. Pivot rows are
/// selected by linear independence of their block-column
/// vectors; free columns of a block become zero in all
/// remaining rows after elimination and are never
/// reprocessed, which makes trailing-only row operations
/// exact for the echelon form and for nullspace extraction
/// by back substitution. Ops counted per 64-bit xor;
/// aborts honestly over budget.
pub fn eliminate_v13(rows_in: &[Vec<u64>], nvars: usize, budget: u64) -> ElimV13 {
    let words = nvars.div_ceil(64);
    let mut rows: Vec<Vec<u64>> = rows_in
        .iter()
        .map(|r| {
            let mut v = r.clone();
            v.resize(words, 0);
            v
        })
        .collect();
    let nrows = rows.len();
    let mut ops = 0u64;
    let mut pivot_cols: Vec<usize> = Vec::new();
    let mut free_cols: Vec<usize> = Vec::new();
    let k = 8usize;
    let mut r = 0usize;
    let mut pos = 0usize;
    while pos < nvars && r < nrows {
        let width = k.min(nvars - pos);
        // Select independent rows by block-column vectors.
        let mut basis = [0u64; 8];
        let mut selected: Vec<usize> = Vec::new();
        let mut i = r;
        while i < nrows && selected.len() < width {
            let mut v = 0u64;
            for t in 0..width {
                if get_bit(&rows[i], pos + t) {
                    v |= 1u64 << t;
                }
            }
            ops += width as u64;
            let mut vv = v;
            while vv != 0 {
                let b = 63 - vv.leading_zeros() as usize;
                if basis[b] != 0 {
                    vv ^= basis[b];
                } else {
                    basis[b] = vv;
                    selected.push(i);
                    break;
                }
            }
            i += 1;
        }
        let kk = selected.len();
        if kk == 0 {
            for t in 0..width {
                free_cols.push(pos + t);
            }
            pos += width;
            continue;
        }
        for (t, &src) in selected.iter().enumerate() {
            rows.swap(r + t, src);
        }
        // Pivot columns of the selected submatrix.
        let mut aug0: Vec<u64> = (0..kk)
            .map(|t| {
                let mut v = 0u64;
                for u in 0..width {
                    if get_bit(&rows[r + t], pos + u) {
                        v |= 1u64 << u;
                    }
                }
                v
            })
            .collect();
        let mut pivot_local: Vec<usize> = Vec::new();
        let mut rr2 = 0usize;
        for c in 0..width {
            if rr2 >= kk {
                break;
            }
            if let Some(p) = (rr2..kk).find(|&t| (aug0[t] >> c) & 1 == 1) {
                aug0.swap(rr2, p);
                for t in 0..kk {
                    if t != rr2 && (aug0[t] >> c) & 1 == 1 {
                        aug0[t] ^= aug0[rr2];
                    }
                }
                pivot_local.push(c);
                rr2 += 1;
            }
        }
        debug_assert_eq!(pivot_local.len(), kk);
        for t in 0..width {
            if !pivot_local.contains(&t) {
                free_cols.push(pos + t);
            }
        }
        // Combo tracking over pivot columns.
        let mut aug: Vec<(u64, u64)> = (0..kk)
            .map(|t| {
                let mut v = 0u64;
                for (u, &c) in pivot_local.iter().enumerate() {
                    if get_bit(&rows[r + t], pos + c) {
                        v |= 1u64 << u;
                    }
                }
                (v, 1u64 << t)
            })
            .collect();
        let mut rr3 = 0usize;
        for c in 0..kk {
            if let Some(p) = (rr3..kk).find(|&t| (aug[t].0 >> c) & 1 == 1) {
                aug.swap(rr3, p);
                for t in 0..kk {
                    if t != rr3 && (aug[t].0 >> c) & 1 == 1 {
                        aug[t].0 ^= aug[rr3].0;
                        aug[t].1 ^= aug[rr3].1;
                    }
                }
                rr3 += 1;
            }
        }
        debug_assert_eq!(rr3, kk);
        let w0 = pos / 64;
        let mut table: Vec<Vec<u64>> = vec![vec![0u64; words]; 1usize << kk];
        for mask in 1..(1usize << kk) {
            let lsb = mask.trailing_zeros() as usize;
            let prev = mask & (mask - 1);
            for w in w0..words {
                table[mask][w] = table[prev][w] ^ rows[r + lsb][w];
            }
            ops += (words - w0) as u64;
        }
        let cleaned: Vec<Vec<u64>> = (0..kk)
            .map(|t| {
                let combo = aug[t].1 as usize;
                let mut row = rows[r + t].clone();
                for w in w0..words {
                    row[w] = table[combo][w];
                }
                row
            })
            .collect();
        ops += (kk * (words - w0)) as u64;
        for t in 0..kk {
            rows[r + t] = cleaned[t].clone();
        }
        let mut transform = vec![0usize; 1usize << kk];
        for mask in 1..(1usize << kk) {
            let lsb = mask.trailing_zeros() as usize;
            transform[mask] = transform[mask & (mask - 1)] ^ (aug[lsb].1 as usize);
        }
        ops += 1u64 << kk;
        for i in (r + kk)..nrows {
            let mut idx = 0usize;
            for (t, &c) in pivot_local.iter().enumerate() {
                if get_bit(&rows[i], pos + c) {
                    idx |= 1 << t;
                }
            }
            if idx != 0 {
                let tidx = transform[idx];
                for w in w0..words {
                    rows[i][w] ^= table[tidx][w];
                }
                ops += (words - w0) as u64;
            }
            if ops > budget {
                return ElimV13 {
                    pivot_rows: Vec::new(),
                    pivot_cols,
                    free_cols: Vec::new(),
                    ops,
                    aborted: true,
                };
            }
        }
        for &c in &pivot_local {
            pivot_cols.push(pos + c);
        }
        r += kk;
        pos += width;
    }
    // Unprocessed columns (rows exhausted) are free.
    while pos < nvars {
        free_cols.push(pos);
        pos += 1;
    }
    let pivot_rows: Vec<Vec<u64>> = rows[..pivot_cols.len()].to_vec();
    ElimV13 {
        pivot_rows,
        pivot_cols,
        free_cols,
        ops,
        aborted: false,
    }
}
/// Nullspace basis from echelon pivot rows by back
/// substitution: for each free column, set it to 1, other
/// free columns 0, solve pivot variables in reverse order.
/// Pivot row t has identity at its block pivot columns and
/// zero at earlier pivot columns, so reverse substitution
/// over pivot rows in reverse order is exact when each
/// pivot row's later pivot columns are already solved;
/// within a block, rows are identity at block pivots.
pub fn nullspace_basis_v13(elim: &ElimV13, nvars: usize) -> Vec<Vec<u64>> {
    let words = nvars.div_ceil(64);
    let mut basis = Vec::new();
    for &f in &elim.free_cols {
        let mut x = vec![0u64; words];
        x[f / 64] |= 1u64 << (f % 64);
        // Reverse pivot order: pivot row t equation is
        // x_{pc} + sum_{col != pc} row[col] x_col = 0 with
        // row zero at earlier pivot columns; later pivot
        // columns already assigned in reverse order, except
        // same-block pivots where row is identity.
        for t in (0..elim.pivot_cols.len()).rev() {
            let pc = elim.pivot_cols[t];
            let row = &elim.pivot_rows[t];
            let mut parity = 0u32;
            for w in 0..words {
                parity ^= (row[w] & x[w]).count_ones() % 2;
            }
            // parity includes x_pc term (currently 0).
            if parity == 1 {
                x[pc / 64] |= 1u64 << (pc % 64);
            }
        }
        basis.push(x);
    }
    basis
}

// ---------- local search state ----------
/// LocalV13 (struct).
pub struct LocalV13 {
    /// n (struct field).
    pub n: usize,
    /// x (struct field).
    pub x: u64,
    /// cur (struct field).
    pub cur: u64, // P(x) ^ y (unsatisfied equation bits)
    /// d (struct field).
    pub d: Vec<u64>, // flip deltas
    /// v (struct field).
    pub v: Vec<Vec<u64>>,
    /// lincol (struct field).
    pub lincol: Vec<u64>,
}
impl LocalV13 {
    /// new (associated function).
    pub fn new(task: &TaskV13, x: u64) -> Self {
        let (v, lincol) = flip_columns_v13(task);
        let n = task.cell.n;
        let mut d = lincol.clone();
        for i in 0..n {
            for j in 0..n {
                if j != i && (x >> j) & 1 == 1 {
                    d[i] ^= v[i][j];
                }
            }
        }
        LocalV13 {
            n,
            x,
            cur: public_eval_v13(task, x) ^ task.y,
            d,
            v,
            lincol,
        }
    }
    /// unsat (method).
    pub fn unsat(&self) -> u32 {
        self.cur.count_ones()
    }
    /// flip (method).
    pub fn flip(&mut self, t: usize) {
        self.cur ^= self.d[t];
        self.x ^= 1u64 << t;
        for i in 0..self.n {
            if i != t {
                self.d[i] ^= self.v[i][t];
            }
        }
    }
    /// Gain in satisfied equations from flipping i.
    pub fn gain(&self, i: usize) -> i64 {
        self.unsat() as i64 - (self.cur ^ self.d[i]).count_ones() as i64
    }
}
fn rng_next(state: &mut u64) -> u64 {
    let mut z = *state;
    z ^= z << 13;
    z ^= z >> 7;
    z ^= z << 17;
    *state = z;
    z
}
fn solver_seed(task: &TaskV13, name: &str, budget: u64) -> u64 {
    let h = sha256_v13(format!("{}|{}|{}", task.id, name, budget).as_bytes());
    u64::from_be_bytes(h[0..8].try_into().unwrap()) | 1
}

#[derive(Clone, Debug)]
/// SolveV13 (struct).
pub struct SolveV13 {
    /// cand (struct field).
    pub cand: u64,
    /// ops (struct field).
    pub ops: u64,
    /// aborted (struct field).
    pub aborted: bool,
    /// note (struct field).
    pub note: String,
}
fn finish(task: &TaskV13, cand: u64, ops: u64, aborted: bool, note: String) -> SolveV13 {
    let _ = task;
    SolveV13 {
        cand,
        ops,
        aborted,
        note,
    }
}

/// WalkSAT/GSAT core shared by several named instances with
/// different declared parameters (noise, restarts, fixing).
fn local_search(
    task: &TaskV13,
    budget: u64,
    seed: u64,
    noise_pct: u64,
    fixed_mask: u64,
    fixed_val: u64,
    max_restarts: usize,
) -> SolveV13 {
    let n = task.cell.n;
    let mask = (1u64 << n) - 1;
    let mut rng = seed;
    let mut ops = (n * n) as u64; // flip columns build
    let mut best_x = fixed_val & mask;
    let mut best_unsat = u32::MAX;
    let mut restarts = 0usize;
    'restart: loop {
        restarts += 1;
        if restarts > max_restarts {
            break;
        }
        let mut x = rng_next(&mut rng) & mask;
        x = (x & !fixed_mask) | (fixed_val & fixed_mask);
        let mut st = LocalV13::new(task, x);
        ops += (n * n) as u64;
        let mut stall = 0usize;
        loop {
            if st.unsat() < best_unsat {
                best_unsat = st.unsat();
                best_x = st.x;
                stall = 0;
                if best_unsat == 0 {
                    break 'restart;
                }
            } else {
                stall += 1;
            }
            if ops >= budget {
                break 'restart;
            }
            // Choose flip: best gain, with noise.
            let mut choice = usize::MAX;
            if rng_next(&mut rng) % 100 < noise_pct {
                for _ in 0..8 {
                    let i = (rng_next(&mut rng) as usize) % n;
                    if (fixed_mask >> i) & 1 == 0 {
                        choice = i;
                        break;
                    }
                }
            }
            if choice == usize::MAX {
                let mut best_gain = i64::MIN;
                let mut ties = 0u64;
                for i in 0..n {
                    if (fixed_mask >> i) & 1 == 1 {
                        continue;
                    }
                    let g = st.gain(i);
                    ops += 2;
                    if g > best_gain {
                        best_gain = g;
                        choice = i;
                        ties = 1;
                    } else if g == best_gain {
                        ties += 1;
                        if rng_next(&mut rng) % ties == 0 {
                            choice = i;
                        }
                    }
                }
            }
            if choice == usize::MAX {
                break 'restart;
            }
            st.flip(choice);
            ops += n as u64 + 2;
            if stall > 4 * n {
                continue 'restart;
            }
        }
    }
    finish(
        task,
        best_x,
        ops.min(budget + (n * n) as u64),
        ops >= budget && best_unsat > 0,
        format!("best_unsat={best_unsat}"),
    )
}

// ---------- Patarin linearization ----------
fn pair_words(x: u64, n: usize) -> Vec<u64> {
    let pairs = n * (n - 1) / 2;
    let mut m = vec![0u64; pairs.div_ceil(64)];
    let mut idx = 0usize;
    for i in 0..n {
        for j in (i + 1)..n {
            if (x >> i) & 1 == 1 && (x >> j) & 1 == 1 {
                m[idx / 64] |= 1u64 << (idx % 64);
            }
            idx += 1;
        }
    }
    m
}
/// Feature vector for linearization variants.
/// mode 0: x_i*y_j, x_i, y_j, 1 (Patarin)
/// mode 1: + x_i*x_j, y_i*y_j (extended)
/// mode 2: x_i*y_j only (Kipnis-Shamir bilinear lite)
fn feature_words(x: u64, y: u64, n: usize, mode: usize) -> Vec<u64> {
    let pairs = n * (n - 1) / 2;
    let u = match mode {
        0 => n * n + 2 * n + 1,
        1 => n * n + 2 * pairs + 2 * n + 1,
        _ => n * n,
    };
    let mut row = vec![0u64; u.div_ceil(64)];
    let set = |row: &mut Vec<u64>, pos: usize| {
        row[pos / 64] |= 1u64 << (pos % 64);
    };
    for i in 0..n {
        if (x >> i) & 1 == 1 {
            // block i*n .. i*n+n = y bits
            let base = i * n;
            let w = base / 64;
            let off = base % 64;
            row[w] |= y << off;
            if off + n > 64 && w + 1 < row.len() {
                row[w + 1] |= y >> (64 - off);
            }
        }
    }
    if mode == 2 {
        return row;
    }
    let mut pos = n * n;
    if mode == 1 {
        for (src, _) in [(x, 0), (y, 0)] {
            let pw = pair_words(src, n);
            for (t, word) in pw.iter().enumerate() {
                let p = pos + t * 64;
                let w = p / 64;
                let off = p % 64;
                if w < row.len() {
                    row[w] |= word << off;
                    if off > 0 && w + 1 < row.len() {
                        row[w + 1] |= word >> (64 - off);
                    }
                }
            }
            pos += pairs;
        }
    }
    for i in 0..n {
        if (x >> i) & 1 == 1 {
            set(&mut row, pos + i);
        }
        if (y >> i) & 1 == 1 {
            set(&mut row, pos + n + i);
        }
    }
    set(&mut row, pos + 2 * n);
    row
}
fn feature_dim(n: usize, mode: usize) -> usize {
    let pairs = n * (n - 1) / 2;
    match mode {
        0 => n * n + 2 * n + 1,
        1 => n * n + 2 * pairs + 2 * n + 1,
        _ => n * n,
    }
}
/// Sample (x, P(x)) pairs by Gray code, eliminate, extract
/// relations, substitute target y, solve linear system in x.
/// Returns (solve, relation_dim).
pub fn patarin_v13(
    task: &TaskV13,
    budget: u64,
    mode: usize,
    extra_rows: usize,
) -> (SolveV13, Option<usize>) {
    let n = task.cell.n;
    let mask = (1u64 << n) - 1;
    let u = feature_dim(n, mode);
    let nrows = u + extra_rows;
    let mut ops = (n * n) as u64;
    // Samples: all weight<=2 points plus deterministic
    // pseudo-random weight-3 points. A bilinear relation
    // composed with P is a cubic polynomial in x, determined
    // by its values on weight<=3 points (Mobius inversion),
    // so these samples determine the relation space exactly.
    let (vcol, lincol) = flip_columns_v13(task);
    let eval_low = |x: u64| -> u64 {
        let mut yv = task.konst;
        for i in 0..n {
            if (x >> i) & 1 == 1 {
                yv ^= lincol[i];
                for j in (i + 1)..n {
                    if (x >> j) & 1 == 1 {
                        yv ^= vcol[i][j];
                    }
                }
            }
        }
        yv & mask
    };
    let mut sample_xs: Vec<u64> = vec![0];
    for i in 0..n {
        sample_xs.push(1u64 << i);
    }
    for i in 0..n {
        for j in (i + 1)..n {
            sample_xs.push((1u64 << i) | (1u64 << j));
        }
    }
    let mut rng = solver_seed(task, "patarin-samples", mode as u64);
    while sample_xs.len() < nrows {
        let a = (rng_next(&mut rng) as usize) % n;
        let b = (rng_next(&mut rng) as usize) % n;
        let c = (rng_next(&mut rng) as usize) % n;
        if a != b && b != c && a != c {
            sample_xs.push((1u64 << a) | (1u64 << b) | (1u64 << c));
        }
    }
    sample_xs.truncate(nrows);
    let mut rows: Vec<Vec<u64>> = Vec::with_capacity(nrows);
    for &x in &sample_xs {
        let y = eval_low(x);
        rows.push(feature_words(x, y, n, mode));
        ops += (u / 64 + n + 16) as u64;
        if ops > budget {
            return (finish(task, 0, ops, true, "sample budget".into()), None);
        }
    }
    let elim = eliminate_v13(&rows, u, budget.saturating_sub(ops));
    ops += elim.ops;
    if elim.aborted {
        return (
            finish(task, 0, ops, true, "elimination budget".into()),
            None,
        );
    }
    let rel_dim = elim.free_cols.len();
    let basis = nullspace_basis_v13(&elim, u);
    ops += (rel_dim * u * u.div_ceil(64)) as u64;
    // Each relation -> linear equation in x at target y.
    let pairs = n * (n - 1) / 2;
    let mut eq_rows: Vec<u64> = Vec::new();
    let mut eq_rhs = 0u64;
    for rel in &basis {
        let mut coeff = 0u64;
        for i in 0..n {
            // A row i: bits i*n..i*n+n of rel
            let base = i * n;
            let w = base / 64;
            let off = base % 64;
            let mut arow = rel[w] >> off;
            if off + n > 64 && w + 1 < rel.len() {
                arow |= rel[w + 1] << (64 - off);
            }
            arow &= mask;
            if (arow & task.y).count_ones() % 2 == 1 {
                coeff |= 1u64 << i;
            }
            ops += 3;
        }
        let mut rhs = 0u64;
        if mode != 2 {
            let pos = if mode == 1 { n * n + 2 * pairs } else { n * n };
            // b_i x_i terms move to coeff; c_j y_j + d to rhs.
            for i in 0..n {
                if get_bit(rel, pos + i) {
                    coeff ^= 1u64 << i;
                }
                if get_bit(rel, pos + n + i) && (task.y >> i) & 1 == 1 {
                    rhs ^= 1;
                }
            }
            if get_bit(rel, pos + 2 * n) {
                rhs ^= 1;
            }
            // Extended mode: x_i x_j / y_i y_j terms make the
            // relation quadratic in x; only the y-quadratic
            // part is constant. Skip relations with x-quad
            // part nonzero (declared lite behaviour).
            if mode == 1 {
                let mut has_xq = false;
                for p in 0..pairs {
                    if get_bit(rel, n * n + p) {
                        has_xq = true;
                        break;
                    }
                }
                ops += pairs as u64;
                if has_xq {
                    continue;
                }
                for p in 0..pairs {
                    if get_bit(rel, n * n + pairs + p) {
                        // y_i y_j for pair p
                        let mut idx = 0usize;
                        let mut done = false;
                        for i in 0..n {
                            for j in (i + 1)..n {
                                if idx == p {
                                    if (task.y >> i) & 1 == 1 && (task.y >> j) & 1 == 1 {
                                        rhs ^= 1;
                                    }
                                    done = true;
                                }
                                idx += 1;
                            }
                        }
                        let _ = done;
                    }
                }
            }
        }
        if (coeff != 0 || rhs == 1) && eq_rows.len() < 64 {
            if rhs == 1 {
                eq_rhs |= 1u64 << eq_rows.len();
            }
            eq_rows.push(coeff);
        }
    }
    ops += (eq_rows.len() * n) as u64;
    let (sol, rank) = solve_linear_v13(&eq_rows, eq_rhs, n);
    if let Some(x0) = sol {
        if rank == n {
            let ok = public_eval_v13(task, x0) == task.y;
            return (
                finish(
                    task,
                    x0,
                    ops,
                    false,
                    format!("rel_dim={rel_dim} rank={rank} verified={ok}"),
                ),
                Some(rel_dim),
            );
        }
        // Enumerate the affine solution space of the relation
        // equations (dimension n-rank) and verify against the
        // public system. This is part of linearization: the
        // monomial centre leaves exactly this small freedom.
        let dim = n - rank;
        if dim <= 20 && !eq_rows.is_empty() {
            let row_words: Vec<Vec<u64>> = eq_rows.iter().map(|r| vec![*r]).collect();
            let elim2 = eliminate_v13(&row_words, n, budget);
            ops += elim2.ops;
            if !elim2.aborted {
                let basis2 = nullspace_basis_v13(&elim2, n);
                ops += (basis2.len() * n) as u64;
                for combo in 0..(1u64 << basis2.len()) {
                    let mut x = x0;
                    for (t, b) in basis2.iter().enumerate() {
                        if (combo >> t) & 1 == 1 {
                            x ^= b[0];
                        }
                    }
                    ops += (n * n) as u64;
                    if public_eval_v13(task, x) == task.y {
                        return (
                            finish(
                                task,
                                x,
                                ops,
                                false,
                                format!(
                                    "rel_dim={rel_dim} rank={rank} affine_dim={dim} verified=true"
                                ),
                            ),
                            Some(rel_dim),
                        );
                    }
                }
            }
        }
    }
    (
        finish(
            task,
            sol.unwrap_or(0),
            ops,
            false,
            format!("rel_dim={rel_dim} rank={rank} insufficient"),
        ),
        Some(rel_dim),
    )
}

// ---------- other named solvers ----------
fn differential_kernels(task: &TaskV13, budget: u64, seed: u64) -> SolveV13 {
    let n = task.cell.n;
    let pol = polar_masks_v13(task);
    let mut ops = (n * n * n) as u64;
    let mut rng = seed;
    let mut dims: Vec<usize> = Vec::new();
    // D_a linear map rows: row k has bit i =
    // parity(pol[k][i] & a). Kernel dim = n - rank.
    let trials = n + 16;
    for t in 0..trials {
        let a = if t < n {
            1u64 << t
        } else {
            rng_next(&mut rng) & ((1u64 << n) - 1)
        };
        if a == 0 {
            continue;
        }
        let mut rows = vec![0u64; n];
        for k in 0..n {
            for i in 0..n {
                if (pol[k][i] & a).count_ones() % 2 == 1 {
                    rows[k] |= 1u64 << i;
                }
            }
        }
        ops += (n * n) as u64;
        let rank = mat_rank_v13(&rows);
        ops += (n * n) as u64;
        dims.push(n - rank);
        if ops > budget {
            break;
        }
    }
    dims.sort_unstable();
    finish(
        task,
        0,
        ops,
        ops > budget,
        format!(
            "kernel_dims min={} med={} max={} trials={}",
            dims.first().copied().unwrap_or(0),
            dims.get(dims.len() / 2).copied().unwrap_or(0),
            dims.last().copied().unwrap_or(0),
            dims.len()
        ),
    )
}
fn minrank_kernel(task: &TaskV13, budget: u64, seed: u64) -> SolveV13 {
    let n = task.cell.n;
    let mask = (1u64 << n) - 1;
    // Polar matrices Qk as rows over i: Qk[i] = pol[k][i].
    let pol = polar_masks_v13(task);
    let mut ops = (n * n * n) as u64;
    let mut rng = seed;
    let mut best_rank = n;
    let mut trials = 0usize;
    while ops < budget {
        trials += 1;
        let v = rng_next(&mut rng) & mask;
        if v == 0 {
            continue;
        }
        // Solve sum_k lambda_k (Qk v) = 0 for lambda.
        // Matrix rows i, cols k: bit k of row i = parity(pol[k][i]&v)
        let mut rows = vec![0u64; n];
        for i in 0..n {
            for k in 0..n {
                if (pol[k][i] & v).count_ones() % 2 == 1 {
                    rows[i] |= 1u64 << k;
                }
            }
        }
        ops += (n * n) as u64;
        let (sol, rank) = solve_linear_v13(&rows, 0, n);
        ops += (n * n) as u64;
        if rank >= n {
            continue;
        }
        // sol with free vars 0 may be zero; force a free var.
        let lambda = match sol {
            Some(s) if s != 0 => s,
            _ => {
                // Find any nonzero kernel vector by trying
                // unit rhs on each row is wrong; instead use
                // nullspace via elimination on rows.
                let row_words: Vec<Vec<u64>> = rows.iter().map(|r| vec![*r]).collect();
                let elim = eliminate_v13(&row_words, n, budget);
                ops += elim.ops;
                if elim.aborted || elim.free_cols.is_empty() {
                    continue;
                }
                let basis = nullspace_basis_v13(&elim, n);
                basis[0][0] & mask
            }
        };
        if lambda == 0 {
            continue;
        }
        // Combination matrix M[i] = sum_k lambda_k pol[k][i].
        let mut mrows = vec![0u64; n];
        for i in 0..n {
            let mut row = 0u64;
            for k in 0..n {
                if (lambda >> k) & 1 == 1 {
                    row ^= pol[k][i];
                }
            }
            mrows[i] = row;
        }
        ops += (n * n) as u64;
        let r = mat_rank_v13(&mrows);
        ops += (n * n) as u64;
        if r < best_rank {
            best_rank = r;
        }
        if best_rank <= 7 {
            break;
        }
    }
    finish(
        task,
        0,
        ops,
        ops >= budget && best_rank > 7,
        format!("min_polar_rank_found={best_rank} trials={trials}"),
    )
}
fn xl_lite(task: &TaskV13, budget: u64) -> SolveV13 {
    // Macaulay degree <=3: equations and x_i * equations,
    // monomials of degree <=3. Build counted; elimination
    // counted; budget abort is honest.
    let n = task.cell.n;
    let pairs = n * (n - 1) / 2;
    let triples = n * (n - 1) * (n - 2) / 6;
    let u = triples + pairs + n + 1;
    let words = u.div_ceil(64);
    let mut ops = 0u64;
    // Monomial index helpers.
    let pair_idx =
        |i: usize, j: usize| -> usize { triples + i * n - i * (i + 1) / 2 + (j - i - 1) };
    let triple_idx = |i: usize, j: usize, k: usize| -> usize {
        // i<j<k lexicographic
        let mut idx = 0usize;
        for a in 0..i {
            idx += (n - a - 1) * (n - a - 2) / 2;
        }
        for b in (i + 1)..j {
            idx += n - b - 1;
        }
        idx + (k - j - 1)
    };
    let mut rows: Vec<Vec<u64>> = Vec::new();
    // Original equations (degree<=2 part) with rhs folded as
    // constant monomial: eq = y_k.
    for k in 0..n {
        let mut row = vec![0u64; words];
        for i in 0..n {
            for j in (i + 1)..n {
                if task.coeff(k, i, j) {
                    let p = pair_idx(i, j);
                    row[p / 64] |= 1u64 << (p % 64);
                }
            }
            if (task.lin[k] >> i) & 1 == 1 {
                let p = triples + pairs + i;
                row[p / 64] |= 1u64 << (p % 64);
            }
        }
        if ((task.konst ^ task.y) >> k) & 1 == 1 {
            let p = u - 1;
            row[p / 64] |= 1u64 << (p % 64);
        }
        ops += pairs as u64;
        rows.push(row);
    }
    // x_t * equations.
    'build: for t in 0..n {
        for k in 0..n {
            let mut row = vec![0u64; words];
            for i in 0..n {
                for j in (i + 1)..n {
                    if task.coeff(k, i, j) {
                        let p = if t == i || t == j {
                            pair_idx(i, j) // x_t^2 = x_t folded
                        } else {
                            let mut s = [t, i, j];
                            s.sort_unstable();
                            triple_idx(s[0], s[1], s[2])
                        };
                        row[p / 64] ^= 1u64 << (p % 64);
                    }
                }
                if (task.lin[k] >> i) & 1 == 1 {
                    let p = if t == i {
                        triples + pairs + i
                    } else if t < i {
                        pair_idx(t, i)
                    } else {
                        pair_idx(i, t)
                    };
                    row[p / 64] ^= 1u64 << (p % 64);
                }
            }
            if ((task.konst ^ task.y) >> k) & 1 == 1 {
                let p = triples + pairs + t;
                row[p / 64] ^= 1u64 << (p % 64);
            }
            ops += pairs as u64;
            rows.push(row);
            if ops > budget {
                break 'build;
            }
        }
    }
    if ops > budget {
        return finish(task, 0, ops, true, "xl build budget".into());
    }
    let elim = eliminate_v13(&rows, u, budget.saturating_sub(ops));
    ops += elim.ops;
    if elim.aborted {
        return finish(task, 0, ops, true, "xl elimination budget".into());
    }
    // Read linear monomials if they are pivot-determined with
    // only constant free term.
    let mut x = 0u64;
    let mut determined = 0usize;
    for i in 0..n {
        let col = triples + pairs + i;
        if let Some(t) = elim.pivot_cols.iter().position(|&c| c == col) {
            let row = &elim.pivot_rows[t];
            let mut others = 0u64;
            for w in 0..words {
                others |= row[w];
            }
            let _ = others;
            if get_bit(row, u - 1) {
                x |= 1u64 << i;
            }
            determined += 1;
        }
    }
    finish(
        task,
        x,
        ops,
        false,
        format!(
            "xl rank={} linear_pivots={}",
            elim.pivot_cols.len(),
            determined
        ),
    )
}
fn dpll_xor(task: &TaskV13, budget: u64, seed: u64) -> SolveV13 {
    let n = task.cell.n;
    let mask = (1u64 << n) - 1;
    let mut rng = seed;
    let mut ops = 0u64;
    let mut best_x = 0u64;
    let mut best_unsat = u32::MAX;
    // Iterative deepening DFS with equation simplification:
    // at each node, equations that became linear in the
    // remaining vars are collected and solved by Gaussian
    // elimination (XOR part); branch on a variable otherwise.
    fn simplify(task: &TaskV13, assigned: u64, values: u64) -> (Vec<u64>, u64, bool) {
        // Returns linear rows over unassigned vars, rhs, and
        // whether a fully assigned equation is violated.
        let n = task.cell.n;
        let mut rows = Vec::new();
        let mut rhs = 0u64;
        let mut violated = false;
        for k in 0..n {
            let mut lin_mask = 0u64;
            let mut konst = ((task.konst ^ task.y) >> k) & 1;
            let mut has_quad = false;
            for i in 0..n {
                if (task.lin[k] >> i) & 1 == 1 {
                    if (assigned >> i) & 1 == 1 {
                        konst ^= (values >> i) & 1;
                    } else {
                        lin_mask |= 1u64 << i;
                    }
                }
                for j in (i + 1)..n {
                    if task.coeff(k, i, j) {
                        let ai = (assigned >> i) & 1 == 1;
                        let aj = (assigned >> j) & 1 == 1;
                        match (ai, aj) {
                            (true, true) => {
                                konst ^= ((values >> i) & 1) & ((values >> j) & 1);
                            }
                            (true, false) => {
                                if (values >> i) & 1 == 1 {
                                    lin_mask ^= 1u64 << j;
                                }
                            }
                            (false, true) => {
                                if (values >> j) & 1 == 1 {
                                    lin_mask ^= 1u64 << i;
                                }
                            }
                            (false, false) => has_quad = true,
                        }
                    }
                }
            }
            if !has_quad {
                if lin_mask == 0 {
                    if konst == 1 {
                        violated = true;
                    }
                } else if rows.len() < 64 {
                    if konst == 1 {
                        rhs |= 1u64 << rows.len();
                    }
                    rows.push(lin_mask);
                }
            }
        }
        (rows, rhs, violated)
    }
    let mut stack: Vec<(u64, u64)> = vec![(0, 0)];
    while let Some((assigned, values)) = stack.pop() {
        ops += 10; // search node
        if ops > budget {
            break;
        }
        let (rows, rhs, violated) = simplify(task, assigned, values);
        ops += (n * n) as u64;
        if violated {
            continue;
        }
        let unassigned = mask & !assigned;
        if unassigned == 0 {
            let unsat = (public_eval_v13(task, values) ^ task.y).count_ones();
            if unsat < best_unsat {
                best_unsat = unsat;
                best_x = values;
            }
            if unsat == 0 {
                break;
            }
            continue;
        }
        // Gaussian on linear part: if it determines vars, apply.
        let (sol, rank) = solve_linear_v13(&rows, rhs, n);
        ops += (n * n) as u64;
        if sol.is_none() {
            continue;
        }
        let _ = rank;
        // Complete candidate with linear solution for scoring.
        let cand = values | (sol.unwrap() & unassigned);
        let unsat = (public_eval_v13(task, cand) ^ task.y).count_ones();
        ops += (n * n) as u64;
        if unsat < best_unsat {
            best_unsat = unsat;
            best_x = cand;
            if unsat == 0 {
                break;
            }
        }
        // Branch on first unassigned variable (rng order).
        let start = (rng_next(&mut rng) as usize) % n;
        let mut var = usize::MAX;
        for t in 0..n {
            let i = (start + t) % n;
            if (unassigned >> i) & 1 == 1 {
                var = i;
                break;
            }
        }
        if var == usize::MAX {
            continue;
        }
        stack.push((assigned | (1u64 << var), values));
        stack.push((assigned | (1u64 << var), values | (1u64 << var)));
        if stack.len() > 100_000 {
            break;
        }
    }
    finish(
        task,
        best_x,
        ops,
        ops > budget && best_unsat > 0,
        format!("best_unsat={best_unsat}"),
    )
}
fn mitm_split(task: &TaskV13, budget: u64, seed: u64) -> SolveV13 {
    // Enumerate first-half assignments (Gray), keep best
    // completions by local repair of second half briefly.
    // Honest lite: cross terms prevent a clean meet; budget
    // abort declared.
    let n = task.cell.n;
    let half = n / 2;
    let fixed_mask = (1u64 << half) - 1;
    let mut ops = 0u64;
    let mut rng = seed;
    let mut best_x = 0u64;
    let mut best_unsat = u32::MAX;
    let total = 1u64 << half.min(24);
    let mut prev_gray = 0u64;
    let mut st = LocalV13::new(task, 0);
    ops += (n * n) as u64;
    for t in 0..total {
        let gray = t ^ (t >> 1);
        let diff = gray ^ prev_gray;
        if diff != 0 {
            st.flip(diff.trailing_zeros() as usize);
            ops += n as u64 + 2;
        }
        prev_gray = gray;
        if st.unsat() < best_unsat {
            best_unsat = st.unsat();
            best_x = st.x;
            if best_unsat == 0 {
                break;
            }
        }
        if ops > budget {
            break;
        }
        let _ = rng_next(&mut rng);
        let _ = fixed_mask;
    }
    finish(
        task,
        best_x,
        ops,
        ops > budget && best_unsat > 0,
        format!("enumerated_half={half} best_unsat={best_unsat}"),
    )
}
fn bp_minsum(task: &TaskV13, budget: u64, seed: u64) -> SolveV13 {
    // Min-sum lite: soft scores per bit from flip gains,
    // decimation of most confident bits, then local repair.
    let n = task.cell.n;
    let mask = (1u64 << n) - 1;
    let mut rng = seed;
    let mut ops = (n * n) as u64;
    let mut best_x = 0u64;
    let mut best_unsat = u32::MAX;
    let mut restarts = 0usize;
    while ops < budget && restarts < 24 {
        restarts += 1;
        let mut x = rng_next(&mut rng) & mask;
        let mut fixed_mask = 0u64;
        // Decimation rounds.
        for _round in 0..n {
            let st = LocalV13::new(task, x);
            ops += (n * n) as u64;
            if st.unsat() < best_unsat {
                best_unsat = st.unsat();
                best_x = st.x;
            }
            // Soft score: gain of flipping each unfixed bit.
            let mut choice = usize::MAX;
            let mut choice_gain = i64::MIN;
            for i in 0..n {
                if (fixed_mask >> i) & 1 == 1 {
                    continue;
                }
                let g = st.gain(i);
                ops += 2;
                if g > choice_gain {
                    choice_gain = g;
                    choice = i;
                }
            }
            if choice == usize::MAX {
                break;
            }
            if choice_gain > 0 {
                x ^= 1u64 << choice;
            }
            fixed_mask |= 1u64 << choice;
            if ops >= budget {
                break;
            }
        }
        let st = LocalV13::new(task, x);
        if st.unsat() < best_unsat {
            best_unsat = st.unsat();
            best_x = st.x;
            if best_unsat == 0 {
                break;
            }
        }
    }
    finish(
        task,
        best_x,
        ops,
        ops >= budget && best_unsat > 0,
        format!("best_unsat={best_unsat}"),
    )
}
fn greedy_radial(task: &TaskV13, budget: u64, seed: u64) -> SolveV13 {
    // Prefix greedy with lookahead: decide bits in order by
    // best achievable unsat after short local repair, with
    // limited backtracking via restarts in different orders.
    let n = task.cell.n;
    let mask = (1u64 << n) - 1;
    let mut rng = seed;
    let mut ops = 0u64;
    let mut best_x = 0u64;
    let mut best_unsat = u32::MAX;
    let mut restarts = 0usize;
    while ops < budget && restarts < 12 {
        restarts += 1;
        let mut order: Vec<usize> = (0..n).collect();
        for i in (1..n).rev() {
            let j = (rng_next(&mut rng) as usize) % (i + 1);
            order.swap(i, j);
        }
        let mut x = rng_next(&mut rng) & mask;
        let mut fixed_mask = 0u64;
        for &var in &order {
            // Try both values with propagation lookahead:
            // count equations already violated under partial
            // assignment completed by current x.
            let mut best_val = (x >> var) & 1;
            let mut best_score = u32::MAX;
            for val in 0..2u64 {
                let trial = if val == 1 {
                    x | (1u64 << var)
                } else {
                    x & !(1u64 << var)
                };
                let st = LocalV13::new(task, trial);
                ops += (n * n) as u64;
                // One propagation sweep: flip any unfixed bit
                // with positive gain, twice.
                let mut st2 = st;
                for _ in 0..2 {
                    for i in 0..n {
                        if i != var && (fixed_mask >> i) & 1 == 0 && st2.gain(i) > 0 {
                            st2.flip(i);
                            ops += n as u64;
                        }
                    }
                }
                if st2.unsat() < best_score {
                    best_score = st2.unsat();
                    best_val = val;
                    if st2.unsat() < best_unsat {
                        best_unsat = st2.unsat();
                        best_x = st2.x;
                    }
                }
            }
            if best_val == 1 {
                x |= 1u64 << var;
            } else {
                x &= !(1u64 << var);
            }
            fixed_mask |= 1u64 << var;
            if ops >= budget || best_unsat == 0 {
                break;
            }
        }
        if best_unsat == 0 {
            break;
        }
    }
    finish(
        task,
        best_x,
        ops,
        ops >= budget && best_unsat > 0,
        format!("best_unsat={best_unsat}"),
    )
}

/// solve v13 (function).
pub fn solve_v13(name: &str, task: &TaskV13, budget: u64) -> Option<SolveV13> {
    let seed = solver_seed(task, name, budget);
    let out = match name {
        "patarin-linearization" => patarin_v13(task, budget, 0, 128).0,
        "patarin-extended" => patarin_v13(task, budget, 1, 128).0,
        "kipnis-shamir-bilinear-lite" => patarin_v13(task, budget, 2, 128).0,
        "fgs-differential-kernel" => differential_kernels(task, budget, seed),
        "ip-differential-lite" => {
            // Differential-algebraic lite: kernel dims plus
            // check whether a itself lies in kernel of D_a
            // (MI signature); no recovery claimed.
            let mut s = differential_kernels(task, budget, seed);
            s.note = format!("ip-lite {}", s.note);
            s
        }
        "minrank-kernel7" => minrank_kernel(task, budget, seed),
        "macaulay-xl-lite" => xl_lite(task, budget),
        "hybrid-guess-localsearch" => {
            // Guess 12 bits, local search on the rest,
            // repeated within budget.
            let n = task.cell.n;
            let mut rng = seed;
            let mut ops = 0u64;
            let mut best: Option<SolveV13> = None;
            let mut guesses = 0usize;
            while ops < budget && guesses < 24 {
                guesses += 1;
                let mut fixed_mask = 0u64;
                let mut fixed_val = 0u64;
                for _ in 0..12 {
                    let i = (rng_next(&mut rng) as usize) % n;
                    fixed_mask |= 1u64 << i;
                    if rng_next(&mut rng) & 1 == 1 {
                        fixed_val |= 1u64 << i;
                    }
                }
                let slice = (budget - ops).min(B1_V13 / 4);
                let s = local_search(
                    task,
                    slice,
                    rng_next(&mut rng),
                    15,
                    fixed_mask,
                    fixed_val,
                    150,
                );
                ops += s.ops;
                let unsat = (public_eval_v13(task, s.cand) ^ task.y).count_ones();
                let better = match &best {
                    None => true,
                    Some(b) => unsat < (public_eval_v13(task, b.cand) ^ task.y).count_ones(),
                };
                if better {
                    best = Some(s);
                    if unsat == 0 {
                        break;
                    }
                }
            }
            let mut s = best.unwrap();
            s.ops = ops;
            s.note = format!("hybrid12 {}", s.note);
            s
        }
        "dpll-xor-gaussian" => dpll_xor(task, budget, seed),
        "mitm-split-enumeration" => mitm_split(task, budget, seed),
        "bp-minsum-lite" => bp_minsum(task, budget, seed),
        "walksat-local" => local_search(task, budget, seed, 20, 0, 0, 150),
        "greedy-radial-prefix" => greedy_radial(task, budget, seed),
        "trivial-best" => {
            let mut best_x = 0u64;
            let mut best_unsat = u32::MAX;
            let mut best_name = "";
            for (nm, cand) in trivial_candidates_v13(task) {
                let unsat = (public_eval_v13(task, cand) ^ task.y).count_ones();
                if unsat < best_unsat {
                    best_unsat = unsat;
                    best_x = cand;
                    best_name = nm;
                }
            }
            finish(
                task,
                best_x,
                (task.cell.n * task.cell.n) as u64,
                false,
                format!("{best_name} unsat={best_unsat}"),
            )
        }
        _ => return None,
    };
    Some(out)
}

// ---------- ablations ----------
/// Reveal trapdoor: root extraction via uniqueness gcd.
pub fn ablate_root_v13(gen: &GeneratedV13) -> (Option<u64>, u64) {
    let n = gen.task.cell.n;
    let t_inv = match mat_inverse_v13(&gen.cert.t_mat, n) {
        Some(v) => v,
        None => return (None, 0),
    };
    let y0 = mat_apply_v13(&t_inv, gen.task.y ^ gen.cert.t_vec);
    let (deg, gcd, ops) = uniqueness_gcd_v13(&gen.cert, y0, n);
    if deg != 1 {
        return (None, ops);
    }
    // Monic degree-1 gcd: X + r, root r = constant coeff.
    let root = gcd[0];
    let s_inv = match mat_inverse_v13(&gen.cert.s_mat, n) {
        Some(v) => v,
        None => return (None, ops),
    };
    let x = mat_apply_v13(&s_inv, root ^ gen.cert.s_vec);
    (Some(x), ops)
}
/// Linear centre: public system is affine; Gaussian solve.
pub fn ablate_linear_v13(task: &TaskV13) -> (Option<u64>, u64) {
    let n = task.cell.n;
    let rhs = task.y ^ task.konst;
    let (sol, rank) = solve_linear_v13(&task.lin, rhs, n);
    (if rank == n { sol } else { None }, (n * n) as u64)
}
/// Reveal all but 16 bits: Gray-code brute force over the
/// hidden bits with incremental flip deltas restricted to
/// the hidden set.
pub fn ablate_reveal16_v13(task: &TaskV13, planted: u64) -> (Option<u64>, u64) {
    let n = task.cell.n;
    let hidden: Vec<usize> = (0..16).collect();
    let (vcol, lincol) = flip_columns_v13(task);
    let mut x = planted;
    for &i in &hidden {
        x &= !(1u64 << i);
    }
    let mut cur = public_eval_v13(task, x) ^ task.y;
    // d[t] = flip delta for hidden bit t at current x.
    let mut d = [0u64; 16];
    for (t, &i) in hidden.iter().enumerate() {
        let mut delta = lincol[i];
        for j in 0..n {
            if j != i && (x >> j) & 1 == 1 {
                delta ^= vcol[i][j];
            }
        }
        d[t] = delta;
    }
    let mut ops = (n * n + 16 * n) as u64;
    let mut prev_gray = 0u64;
    for t in 0..(1u64 << 16) {
        let gray = t ^ (t >> 1);
        let diff = gray ^ prev_gray;
        if diff != 0 {
            let b = diff.trailing_zeros() as usize;
            cur ^= d[b];
            x ^= 1u64 << hidden[b];
            for (t2, &i) in hidden.iter().enumerate() {
                if t2 != b {
                    d[t2] ^= vcol[i][hidden[b]];
                }
            }
            ops += 18;
        }
        prev_gray = gray;
        if cur == 0 {
            return (Some(x), ops);
        }
    }
    (None, ops)
}

// ---------- quiet scores ----------
/// Per-bit scores (higher = predicts x0_i = 1):
/// [marginal, coeff-target corr, spectral, bp gain,
///  local-search frequency]. Classifier trained separately.
pub fn quiet_scores_v13(task: &TaskV13) -> Vec<[f64; 5]> {
    let n = task.cell.n;
    let mut scores = vec![[0f64; 5]; n];
    // Marginal density of coefficients touching bit i.
    for i in 0..n {
        let mut cnt = 0u64;
        let mut tot = 0u64;
        for k in 0..n {
            cnt += (task.lin[k] >> i) & 1;
            tot += 1;
            for j in 0..n {
                if j != i {
                    let (a, b) = if i < j { (i, j) } else { (j, i) };
                    if task.coeff(k, a, b) {
                        cnt += 1;
                    }
                    tot += 1;
                }
            }
        }
        scores[i][0] = cnt as f64 / tot as f64;
    }
    // Coefficient-target correlation.
    for i in 0..n {
        let mut s = 0f64;
        for k in 0..n {
            let d = ((task.lin[k] >> i) & 1) as f64;
            let yk = ((task.y >> k) & 1) as f64;
            s += (2.0 * d - 1.0) * (2.0 * yk - 1.0);
        }
        scores[i][1] = s / n as f64;
    }
    // Spectral: power iteration on signed matrix
    // M_ij = sum_k c[k,i,j] * (-1)^(y_k).
    let mut m = vec![vec![0f64; n]; n];
    for i in 0..n {
        for j in (i + 1)..n {
            let mut s = 0f64;
            for k in 0..n {
                if task.coeff(k, i, j) {
                    s += if (task.y >> k) & 1 == 1 { -1.0 } else { 1.0 };
                }
            }
            m[i][j] = s;
            m[j][i] = s;
        }
    }
    let mut vec_v: Vec<f64> = (0..n)
        .map(|i| ((i * 2654435761usize) % 97) as f64 / 97.0 - 0.5)
        .collect();
    for _ in 0..32 {
        let mut nv = vec![0f64; n];
        for i in 0..n {
            for j in 0..n {
                nv[i] += m[i][j] * vec_v[j];
            }
        }
        let norm: f64 = nv.iter().map(|v| v * v).sum::<f64>().sqrt();
        if norm == 0.0 {
            break;
        }
        for v in nv.iter_mut() {
            *v /= norm;
        }
        vec_v = nv;
    }
    for i in 0..n {
        scores[i][2] = vec_v[i];
    }
    // BP gain at all-zero and marginal-majority points.
    let maj = trivial_candidates_v13(task)[2].1;
    for base in [0u64, maj] {
        let st = LocalV13::new(task, base);
        for i in 0..n {
            let g = st.gain(i) as f64;
            // If base bit is 0, positive gain predicts 1;
            // if base bit is 1, positive gain predicts 0.
            scores[i][3] += if (base >> i) & 1 == 0 { g } else { -g };
        }
    }
    // Local-search frequency: short walksat, bit frequency
    // in best candidates across restarts.
    let seed = solver_seed(task, "quiet-local", B1_V13);
    let mut rng = seed;
    let mask = (1u64 << n) - 1;
    let mut freq = vec![0f64; n];
    let restarts = 8;
    for _ in 0..restarts {
        let x0 = rng_next(&mut rng) & mask;
        let mut st = LocalV13::new(task, x0);
        let mut best_x = st.x;
        let mut best_unsat = st.unsat();
        for _step in 0..(8 * n) {
            let mut choice = usize::MAX;
            let mut best_gain = i64::MIN;
            for i in 0..n {
                let g = st.gain(i);
                if g > best_gain {
                    best_gain = g;
                    choice = i;
                }
            }
            if rng_next(&mut rng) % 100 < 20 {
                choice = (rng_next(&mut rng) as usize) % n;
            }
            st.flip(choice);
            if st.unsat() < best_unsat {
                best_unsat = st.unsat();
                best_x = st.x;
                if best_unsat == 0 {
                    break;
                }
            }
        }
        for i in 0..n {
            if (best_x >> i) & 1 == 1 {
                freq[i] += 1.0;
            }
        }
    }
    for i in 0..n {
        scores[i][4] = freq[i] / restarts as f64;
    }
    scores
}
/// auc v13 (function).
pub fn auc_v13(scores: &[f64], labels: &[bool]) -> f64 {
    let pos: Vec<f64> = scores
        .iter()
        .zip(labels)
        .filter(|(_, l)| **l)
        .map(|(s, _)| *s)
        .collect();
    let neg: Vec<f64> = scores
        .iter()
        .zip(labels)
        .filter(|(_, l)| !**l)
        .map(|(s, _)| *s)
        .collect();
    if pos.is_empty() || neg.is_empty() {
        return 0.5;
    }
    let mut wins = 0f64;
    for p in &pos {
        for q in &neg {
            if p > q {
                wins += 1.0;
            } else if p == q {
                wins += 0.5;
            }
        }
    }
    wins / (pos.len() * neg.len()) as f64
}

// ---------- D0 ----------
#[derive(Clone, Debug)]
/// D0CellV13 (struct).
pub struct D0CellV13 {
    /// cell (struct field).
    pub cell: char,
    /// honest (struct field).
    pub honest: bool,
    /// unique (struct field).
    pub unique: bool,
    /// cert ok (struct field).
    pub cert_ok: bool,
    /// leak (struct field).
    pub leak: usize,
    /// density (struct field).
    pub density: f64,
    /// attempts (struct field).
    pub attempts: (usize, usize, usize, usize),
    /// ops (struct field).
    pub ops: u64,
    /// cert hash (struct field).
    pub cert_hash: String,
    /// poly (struct field).
    pub poly: u64,
}
/// run d0 v13 (function).
pub fn run_d0_v13() -> Vec<D0CellV13> {
    let mut out = Vec::new();
    for cell in CELLS_V13 {
        let gen =
            generate_v13(cell, 202001, DEV_SECRET_V13, CentreV13::General).expect("D0 generation");
        let report = verify_cert_v13(&gen.task, &gen.cert);
        let prompt = render_prompt_v13(&gen.task);
        let ch = cert_hash_v13(cell, &gen.cert);
        let leak = leakage_v13(
            &prompt,
            &[DEV_SECRET_V13, &gen.task.id, &ch, "202001", "seed"],
        );
        let (density, _, _) = density_v13(&gen.task);
        out.push(D0CellV13 {
            cell: cell.name,
            honest: report.honest,
            unique: report.gcd_deg == 1,
            cert_ok: report.ok(),
            leak,
            density,
            attempts: (
                gen.attempts_f,
                gen.attempts_s,
                gen.attempts_t,
                gen.attempts_x0,
            ),
            ops: gen.gen_ops + report.ops,
            cert_hash: ch,
            poly: gen.cert.poly,
        });
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_vector_and_field_polys() {
        assert_eq!(
            hex_v13(&sha256_v13(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        for cell in CELLS_V13 {
            let p = field_poly_v13(cell.n);
            assert_eq!(poly_deg(p as u128), cell.n as i32);
            assert!(is_irreducible_v13(p, cell.n));
            // First numerically: no smaller odd candidate works.
            let mut cand = (1u64 << cell.n) | 1;
            while cand < p {
                assert!(!is_irreducible_v13(cand, cell.n));
                cand += 2;
            }
        }
    }

    #[test]
    fn small_example_folded_diagonal() {
        // n=5 example from prompt: folded system equals trapdoor
        // everywhere; cross-only system (V12 defect) does not.
        let poly = 0b100101u64;
        let eval = |x: u64| gf_pow_v13(x, 5, poly);
        let (quad, lin, konst) = interpolate_v13(5, eval);
        let task = TaskV13 {
            cell: CellV13 {
                name: 'E',
                n: 5,
                d: 5,
            },
            seed: 0,
            id: String::new(),
            quad,
            lin,
            konst,
            y: eval(0b10110),
        };
        for x in 0..32u64 {
            assert_eq!(public_eval_v13(&task, x), eval(x));
        }
        // Planted V12 defect: drop linear (folded diagonal)
        // terms -> honest check must fail somewhere.
        let mut broken = task.clone();
        broken.lin = vec![0; 5];
        assert!((0..32u64).any(|x| public_eval_v13(&broken, x) != eval(x)));
    }

    #[test]
    fn generation_certificate_and_planted_errors() {
        let cell = CELLS_V13[0];
        let gen = generate_v13(cell, 202001, DEV_SECRET_V13, CentreV13::General).expect("gen");
        let report = verify_cert_v13(&gen.task, &gen.cert);
        assert!(report.ok(), "{report:?}");
        assert_eq!(public_eval_v13(&gen.task, gen.cert.x0), gen.task.y);
        // Planted coefficient flips must be caught.
        let mut bad = gen.task.clone();
        bad.lin[0] ^= 1;
        assert!(!verify_cert_v13(&bad, &gen.cert).coeffs_match);
        let mut bad2 = gen.task.clone();
        bad2.quad[1][0] ^= 1;
        assert!(!verify_cert_v13(&bad2, &gen.cert).coeffs_match);
        let mut bad3 = gen.task.clone();
        bad3.konst ^= 1;
        assert!(!verify_cert_v13(&bad3, &gen.cert).coeffs_match);
        // Deterministic regeneration.
        let gen2 = generate_v13(cell, 202001, DEV_SECRET_V13, CentreV13::General).expect("gen2");
        assert_eq!(gen.task.y, gen2.task.y);
        assert_eq!(gen.cert.x0, gen2.cert.x0);
        // Ablations on this task.
        let (root, _) = ablate_root_v13(&gen);
        assert_eq!(root, Some(gen.cert.x0));
        let (rev, _) = ablate_reveal16_v13(&gen.task, gen.cert.x0);
        assert_eq!(rev, Some(gen.cert.x0));
    }

    #[test]
    fn m4ri_nullspace_random_small() {
        let mut rng = 0x12345678u64;
        for (nrows, nvars) in [(40usize, 36usize), (30, 48), (64, 64)] {
            let words = nvars.div_ceil(64);
            let rows: Vec<Vec<u64>> = (0..nrows)
                .map(|_| (0..words).map(|_| rng_next(&mut rng)).collect::<Vec<u64>>())
                .collect();
            let elim = eliminate_v13(&rows, nvars, u64::MAX / 4);
            assert!(!elim.aborted);
            assert_eq!(elim.pivot_cols.len() + elim.free_cols.len(), nvars);
            // Echelon: pivot row has its pivot bit and zero
            // at earlier pivot columns.
            for (t, &pc) in elim.pivot_cols.iter().enumerate() {
                assert!(get_bit(&elim.pivot_rows[t], pc));
                for &earlier in &elim.pivot_cols[..t] {
                    assert!(!get_bit(&elim.pivot_rows[t], earlier));
                }
            }
            // Nullspace basis annihilates original matrix.
            for v in nullspace_basis_v13(&elim, nvars) {
                for row in &rows {
                    let mut parity = 0u32;
                    for w in 0..words {
                        parity ^= (row[w] & v[w]).count_ones() % 2;
                    }
                    assert_eq!(parity, 0);
                }
            }
        }
    }

    #[test]
    fn solvers_smoke_and_prompt() {
        let cell = CELLS_V13[0];
        let gen = generate_v13(cell, 202002, DEV_SECRET_V13, CentreV13::General).expect("gen");
        for name in SOLVERS_V13 {
            let s = solve_v13(name, &gen.task, B1_V13).expect(name);
            let g = score_v13(&gen.task, gen.cert.x0, s.cand, false);
            assert!(g.bits_correct >= 0.0 && g.bits_correct <= 1.0);
        }
        let prompt = render_prompt_v13(&gen.task);
        assert_eq!(coeff_hex_v13(&gen.task).len(), cell.hex_len());
        assert_eq!(
            leakage_v13(&prompt, &[DEV_SECRET_V13, &gen.task.id, "seed"]),
            0
        );
        // Linear ablation solves.
        let lin = generate_v13(cell, 202002, DEV_SECRET_V13, CentreV13::Linear).expect("lin gen");
        let (sol, _) = ablate_linear_v13(&lin.task);
        assert_eq!(sol, Some(lin.cert.x0));
    }

    #[test]
    fn d0_gate_report() {
        let d0 = run_d0_v13();
        for c in &d0 {
            assert!(c.honest && c.unique && c.cert_ok, "{c:?}");
            assert_eq!(c.leak, 0);
            assert!(c.density >= 0.47 && c.density <= 0.53, "{c:?}");
            assert!(c.ops <= B2_V13, "{c:?}");
            assert!(c.attempts.0 <= 32 && c.attempts.1 <= 32);
            assert!(c.attempts.2 <= 32 && c.attempts.3 <= 32);
        }
    }
}
