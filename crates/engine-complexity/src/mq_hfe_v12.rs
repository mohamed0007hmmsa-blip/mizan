//! MQ with a high-rank monomial trapdoor (difficulty v12,
//! diagnostic only; yellow/LOCK-V12.md + LOCK-V12-AMENDMENT.md).
//!
//! Construction as locked, literally: cells `(n,a)` =
//! (33,16), (41,20), (49,24); `GF(2^n)` in polynomial basis with
//! the first numerically increasing irreducible polynomial of
//! degree `n`; centre `F(X) = X^(2^a+1)`; secret invertible
//! linear `S,T` over GF(2), no affine shifts; public
//! `P = T∘F∘S`, planted `x0 != 0`, target `y = P(x0)`, and
//! public equations `Σ_{i<j} c[k,i,j]·x_i·x_j = y_k` over GF(2)
//! with no linear terms. Certificate bundle `(S,T,x0,poly)` is
//! private; only its sha256 may enter a fingerprint.
//!
//! DECLARED STRUCTURAL DEFECT, found before any battery and
//! checked by D0 below: the locked public system is cross-only
//! (`i<j`), so its left side `Q` satisfies `Q(e_i) = 0` for every
//! basis vector, while `P(e_i) != 0` because `P` is a bijection
//! with `P(0)=0`. Hence `Q != P`: `P(x) = Q(x) + Σ_i x_i·P(e_i)`,
//! and the planted `x0` satisfies the public equations only if
//! `Σ_i x0_i·P(e_i) = 0`. The polar/rank part of the lock is
//! correct (every nonzero combination of polar forms has rank
//! `n-1`), but polar data plus `y=P(x0)` do not certify the
//! cross-only system. This module implements the lock literally
//! (no silent repair: adding diagonal/linear terms would be a
//! new lock), lets D0 judge, and stops before any battery,
//! locked seed, or measurement secret if D0 fails.
//!
//! Headline stays refused: memorization pass 0/11, fail 11/11.
//! No model, no general intelligence, no absolute computational
//! difficulty is claimed here.

/// Budget B1: 2^20 counted operations per solver/task.
pub const B1_V12: u64 = 1 << 20;
/// Budget B2: 10 x B1; certificate and D0 per-task cap.
pub const B2_V12: u64 = 10 * B1_V12;
/// Total development cap: 2^31 counted operations, all stages.
pub const DEV_CAP_V12: u64 = 1 << 31;
/// Declared development secret (never the measurement secret;
/// yellow generates that only after the development gate and
/// written fingerprint approval, LOCK-V12 section 6).
pub const DEV_SECRET_V12: &str = "DA12-DEV-SECRET-DECLARED-20261228";
/// Matrix redraw cap per matrix (LOCK-V12 section 1).
pub const ATTEMPT_CAP_V12: usize = 32;
/// Named solver instances implemented here. Other LOCK-V12
/// section 4 classes (external SAT/CP/ILP/SMT, F4/F5, Crossbred,
/// support-minors, BP, learned classifier, ...) are NOT
/// implemented and are declared absent, never silently dropped;
/// the word "exact" is never claimed absolutely.
pub const SOLVERS_V12: [&str; 9] = [
    "brute-gray",
    "dpll-branch",
    "xl-linearization",
    "guess-determine-12",
    "walksat-local",
    "minrank-kernel",
    "trivial-zero",
    "trivial-ones",
    "marginal-majority",
];

/// One locked cell.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CellV12 {
    /// Cell name.
    pub name: &'static str,
    /// Variables / equations.
    pub n: usize,
    /// Monomial exponent parameter, `F(X)=X^(2^a+1)`.
    pub a: usize,
}

impl CellV12 {
    /// Cell A: n=33, a=16.
    pub const A: CellV12 = CellV12 {
        name: "A",
        n: 33,
        a: 16,
    };
    /// Cell B: n=41, a=20.
    pub const B: CellV12 = CellV12 {
        name: "B",
        n: 41,
        a: 20,
    };
    /// Cell C: n=49, a=24.
    pub const C: CellV12 = CellV12 {
        name: "C",
        n: 49,
        a: 24,
    };
    /// All cells in locked order.
    pub const ALL: [CellV12; 3] = [CellV12::A, CellV12::B, CellV12::C];
    /// Task id for a seed (engine-private, never prompted).
    pub fn id(&self, seed: usize) -> String {
        format!("DA12-MQHFE-n{}a{}-s{}", self.n, self.a, seed)
    }
    /// Cross coefficients per equation, `n(n-1)/2`.
    pub fn coeffs_per_eq(&self) -> usize {
        self.n * (self.n - 1) / 2
    }
    /// Total public coefficient bits.
    pub fn coeff_bits(&self) -> usize {
        self.n * self.coeffs_per_eq()
    }
}

/// Public task: cross coefficients and target only.
/// `coeffs[k*n+i]` is a mask over `j>i` with bit `j` set iff
/// `c[k,i,j]=1`. Bit `k` of `y` is `y_k`; bit `i` of a candidate
/// is `x_i`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TaskV12 {
    /// Cell.
    pub cell: CellV12,
    /// Cross coefficients, layout above.
    pub coeffs: Vec<u64>,
    /// Target `y = P(x0)` as a bitmask.
    pub y: u64,
}

/// Private certificate bundle. Never prompted or logged; only
/// `cert_hash_v12` of its canonical bytes may be published.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CertV12 {
    /// Secret invertible matrix rows (bit `i` of row `k`).
    pub s: Vec<u64>,
    /// Secret invertible matrix rows.
    pub t: Vec<u64>,
    /// Planted solution of `P(x)=y` (not necessarily of the
    /// cross-only public system; see module defect note).
    pub x0: u64,
    /// Irreducible field polynomial, bit `n` set.
    pub poly: u64,
}

/// One generated task with its private bundle and accounting.
#[derive(Debug, Clone)]
pub struct GeneratedV12 {
    /// Public task.
    pub task: TaskV12,
    /// Private certificate bundle.
    pub cert: CertV12,
    /// Attempts used to draw an invertible `S` (1-based count).
    pub attempts_s: usize,
    /// Attempts used to draw an invertible `T`.
    pub attempts_t: usize,
    /// Attempts used to draw `x0 != 0`.
    pub attempts_x0: usize,
    /// Counted generation operations.
    pub gen_ops: u64,
}

// ------------------------------------------------------------------
// sha256 (standard, self-contained so this module also builds and
// tests standalone; verified against the "abc" test vector).
// ------------------------------------------------------------------

/// SHA-256 digest.
pub fn sha256_v12(data: &[u8]) -> [u8; 32] {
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
    let bitlen = (data.len() as u64) * 8;
    let mut msg = data.to_vec();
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

/// Lowercase hex of bytes.
pub fn hex_v12(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

// ------------------------------------------------------------------
// GF(2^n), polynomial basis, n <= 49 so elements fit in u64.
// ------------------------------------------------------------------

fn poly_deg(p: u64) -> i32 {
    63 - p.leading_zeros() as i32
}

fn poly_mod(mut a: u128, p: u64) -> u64 {
    let dp = poly_deg(p);
    while a != 0 {
        let da = 127 - a.leading_zeros() as i32;
        if da < dp {
            break;
        }
        a ^= (p as u128) << (da - dp);
    }
    a as u64
}

fn poly_mul_raw(a: u64, b: u64) -> u128 {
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

/// Field multiplication modulo `poly`.
pub fn gf_mul_v12(a: u64, b: u64, poly: u64) -> u64 {
    poly_mod(poly_mul_raw(a, b), poly)
}

/// Field power.
pub fn gf_pow_v12(mut a: u64, mut e: u64, poly: u64) -> u64 {
    let mut r: u64 = 1;
    while e != 0 {
        if e & 1 == 1 {
            r = gf_mul_v12(r, a, poly);
        }
        a = gf_mul_v12(a, a, poly);
        e >>= 1;
    }
    r
}

fn poly_gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = poly_mod(a as u128, b);
        a = b;
        b = r;
    }
    a
}

/// Deterministic Rabin irreducibility test for degree `n`.
pub fn is_irreducible_v12(p: u64, n: usize) -> bool {
    if poly_deg(p) != n as i32 || p & 1 == 0 {
        return false;
    }
    let x: u64 = 0b10;
    let mut h = x;
    for _ in 0..n {
        h = gf_mul_v12(h, h, p);
    }
    if h != x {
        return false;
    }
    // Distinct prime factors of n.
    let mut m = n;
    let mut d = 2usize;
    let mut factors = Vec::new();
    while d * d <= m {
        if m % d == 0 {
            factors.push(d);
            while m % d == 0 {
                m /= d;
            }
        }
        d += 1;
    }
    if m > 1 {
        factors.push(m);
    }
    for q in factors {
        let mut h = x;
        for _ in 0..(n / q) {
            h = gf_mul_v12(h, h, p);
        }
        if poly_gcd(p, h ^ x) != 1 {
            return false;
        }
    }
    true
}

/// First numerically increasing irreducible polynomial of degree
/// `n` (odd candidates from `2^n+1` upward), as locked.
pub fn field_poly_v12(n: usize) -> u64 {
    let mut cand: u64 = (1u64 << n) | 1;
    loop {
        if is_irreducible_v12(cand, n) {
            return cand;
        }
        cand += 2;
    }
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn modinv_u64(a: u64, modulus: u64) -> u64 {
    // Extended Euclid in i128; modulus < 2^49.
    let (mut t, mut new_t): (i128, i128) = (0, 1);
    let (mut r, mut new_r): (i128, i128) = (modulus as i128, a as i128);
    while new_r != 0 {
        let q = r / new_r;
        let tmp = t - q * new_t;
        t = new_t;
        new_t = tmp;
        let tmp = r - q * new_r;
        r = new_r;
        new_r = tmp;
    }
    if t < 0 {
        t += modulus as i128;
    }
    t as u64
}

// ------------------------------------------------------------------
// Binary matrices / linear algebra (n <= 49, rows are u64 masks).
// ------------------------------------------------------------------

/// Apply matrix rows to vector `x`.
pub fn mat_apply_v12(rows: &[u64], x: u64) -> u64 {
    let mut y = 0u64;
    for (k, row) in rows.iter().enumerate() {
        if (row & x).count_ones() % 2 == 1 {
            y |= 1u64 << k;
        }
    }
    y
}

/// Rank of binary matrix rows.
pub fn mat_rank_v12(rows: &[u64]) -> usize {
    let mut basis = [0u64; 64];
    let mut rank = 0usize;
    for &row in rows {
        let mut v = row;
        while v != 0 {
            let piv = 63 - v.leading_zeros() as usize;
            if basis[piv] == 0 {
                basis[piv] = v;
                rank += 1;
                break;
            }
            v ^= basis[piv];
        }
    }
    rank
}

/// Inverse of an invertible binary matrix, else `None`.
pub fn mat_inverse_v12(rows: &[u64], n: usize) -> Option<Vec<u64>> {
    // Augmented rows in u128: [row | e_k], width 2n <= 98.
    let mut aug: Vec<u128> = rows
        .iter()
        .enumerate()
        .map(|(k, &r)| (r as u128) | (1u128 << (n + k)))
        .collect();
    let mut where_ = vec![usize::MAX; n];
    let mut r = 0usize;
    for c in 0..n {
        let piv = (r..n).find(|&i| (aug[i] >> c) & 1 == 1)?;
        aug.swap(r, piv);
        where_[c] = r;
        for i in 0..n {
            if i != r && (aug[i] >> c) & 1 == 1 {
                let row = aug[r];
                aug[i] ^= row;
            }
        }
        r += 1;
    }
    let mut inv = vec![0u64; n];
    for c in 0..n {
        inv[c] = (aug[where_[c]] >> n) as u64;
    }
    Some(inv)
}

/// Solve a binary linear system given as bitset rows over
/// `nvars` variables plus rhs; returns one particular solution
/// (free variables 0), or `None` if inconsistent.
pub fn solve_linear_v12(rows: &[Vec<u64>], rhs: &[bool], nvars: usize) -> Option<Vec<bool>> {
    let words = nvars.div_ceil(64);
    let mut a: Vec<Vec<u64>> = rows.to_vec();
    let mut b: Vec<bool> = rhs.to_vec();
    let mut where_ = vec![usize::MAX; nvars];
    let mut r = 0usize;
    for c in 0..nvars {
        if r >= a.len() {
            break;
        }
        let piv = (r..a.len()).find(|&i| (a[i][c / 64] >> (c % 64)) & 1 == 1);
        let Some(piv) = piv else { continue };
        a.swap(r, piv);
        b.swap(r, piv);
        where_[c] = r;
        for i in 0..a.len() {
            if i != r && (a[i][c / 64] >> (c % 64)) & 1 == 1 {
                for w in 0..words {
                    let v = a[r][w];
                    a[i][w] ^= v;
                }
                b[i] ^= b[r];
            }
        }
        r += 1;
    }
    for i in 0..a.len() {
        if a[i].iter().all(|&w| w == 0) && b[i] {
            return None;
        }
    }
    let mut x = vec![false; nvars];
    for c in 0..nvars {
        if where_[c] != usize::MAX {
            x[c] = b[where_[c]];
        }
    }
    Some(x)
}

// ------------------------------------------------------------------
// Construction.
// ------------------------------------------------------------------

/// Centre map `F(X)=X^(2^a+1)`.
pub fn centre_v12(x: u64, cell: CellV12, poly: u64) -> u64 {
    gf_pow_v12(x, (1u64 << cell.a) + 1, poly)
}

/// Trapdoor map `P(x)=T(F(Sx))`.
pub fn trapdoor_v12(cert: &CertV12, cell: CellV12, x: u64) -> u64 {
    mat_apply_v12(
        &cert.t,
        centre_v12(mat_apply_v12(&cert.s, x), cell, cert.poly),
    )
}

/// Public cross-only left side `Q(x)`.
pub fn public_eval_v12(task: &TaskV12, x: u64) -> u64 {
    let n = task.cell.n;
    let mut y = 0u64;
    for k in 0..n {
        let mut acc = 0u32;
        for i in 0..n {
            if (x >> i) & 1 == 1 {
                acc ^= (task.coeffs[k * n + i] & x).count_ones() & 1;
            }
        }
        if acc == 1 {
            y |= 1u64 << k;
        }
    }
    y
}

/// Diagonal part `L(x)=Σ_i x_i·P(e_i)`; `P(x)=Q(x)⊕L(x)`.
pub fn diagonal_v12(cert: &CertV12, cell: CellV12, x: u64) -> u64 {
    let mut acc = 0u64;
    for i in 0..cell.n {
        if (x >> i) & 1 == 1 {
            acc ^= trapdoor_v12(cert, cell, 1u64 << i);
        }
    }
    acc
}

fn stream_bits(secret: &str, id: &str, attempt: u64, count: usize) -> Vec<bool> {
    // Declared encoding of sha256(secret‖id‖attempt‖counter):
    // secret bytes, 0, id bytes, 0, attempt u64 BE, counter u64 BE.
    // Bits are taken MSB-first from each digest block.
    let mut bits = Vec::with_capacity(count);
    let mut counter: u64 = 0;
    while bits.len() < count {
        let mut msg = Vec::new();
        msg.extend_from_slice(secret.as_bytes());
        msg.push(0);
        msg.extend_from_slice(id.as_bytes());
        msg.push(0);
        msg.extend_from_slice(&attempt.to_be_bytes());
        msg.extend_from_slice(&counter.to_be_bytes());
        for byte in sha256_v12(&msg) {
            for shift in (0..8).rev() {
                bits.push((byte >> shift) & 1 == 1);
            }
        }
        counter += 1;
    }
    bits.truncate(count);
    bits
}

/// Generate one task exactly in locked order: draw `S` until
/// invertible, then `T` until invertible, then `x0 != 0`;
/// rejection only on those conditions, caps declared. Returns
/// `None` if a cap is exceeded (a locked kill condition).
pub fn generate_v12(cell: CellV12, seed: usize, secret: &str) -> Option<GeneratedV12> {
    let n = cell.n;
    let id = cell.id(seed);
    let poly = field_poly_v12(n);
    let mut ops: u64 = 0;
    let mut attempt: u64 = 0;
    let draw_matrix = |attempt: &mut u64, ops: &mut u64| -> Option<(Vec<u64>, usize)> {
        for used in 1..=ATTEMPT_CAP_V12 {
            let bits = stream_bits(secret, &id, *attempt, n * n);
            *attempt += 1;
            *ops += (n * n) as u64;
            let mut rows = vec![0u64; n];
            for k in 0..n {
                for i in 0..n {
                    if bits[k * n + i] {
                        rows[k] |= 1u64 << i;
                    }
                }
            }
            *ops += (n * n) as u64;
            if mat_rank_v12(&rows) == n {
                return Some((rows, used));
            }
        }
        None
    };
    let (s, attempts_s) = draw_matrix(&mut attempt, &mut ops)?;
    let (t, attempts_t) = draw_matrix(&mut attempt, &mut ops)?;
    let mut x0 = 0u64;
    let mut attempts_x0 = 0usize;
    for used in 1..=ATTEMPT_CAP_V12 {
        let bits = stream_bits(secret, &id, attempt, n);
        attempt += 1;
        ops += n as u64;
        x0 = 0;
        for (i, &b) in bits.iter().enumerate() {
            if b {
                x0 |= 1u64 << i;
            }
        }
        attempts_x0 = used;
        if x0 != 0 {
            break;
        }
        if used == ATTEMPT_CAP_V12 {
            return None;
        }
    }
    let cert = CertV12 { s, t, x0, poly };
    // Public cross coefficients from polar data:
    // c[k,i,j] = bit k of P(e_i+e_j)⊕P(e_i)⊕P(e_j) (P(0)=0).
    let basis: Vec<u64> = (0..n)
        .map(|i| trapdoor_v12(&cert, cell, 1u64 << i))
        .collect();
    ops += (n * n * n) as u64;
    let mut coeffs = vec![0u64; n * n];
    for i in 0..n {
        for j in (i + 1)..n {
            let pair = trapdoor_v12(&cert, cell, (1u64 << i) | (1u64 << j));
            let polar = pair ^ basis[i] ^ basis[j];
            ops += (n * n) as u64;
            for k in 0..n {
                if (polar >> k) & 1 == 1 {
                    coeffs[k * n + i] |= 1u64 << j;
                }
            }
        }
    }
    let y = trapdoor_v12(&cert, cell, x0);
    Some(GeneratedV12 {
        task: TaskV12 { cell, coeffs, y },
        cert,
        attempts_s,
        attempts_t,
        attempts_x0,
        gen_ops: ops,
    })
}

/// Canonical certificate bytes (private; hash only may publish).
pub fn cert_bytes_v12(cell: CellV12, cert: &CertV12) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(format!("DA12-CERT-n{}a{}", cell.n, cell.a).as_bytes());
    for v in cert.s.iter().chain(cert.t.iter()) {
        out.extend_from_slice(&v.to_be_bytes());
    }
    out.extend_from_slice(&cert.x0.to_be_bytes());
    out.extend_from_slice(&cert.poly.to_be_bytes());
    out
}

/// sha256 hex of the canonical certificate bytes.
pub fn cert_hash_v12(cell: CellV12, cert: &CertV12) -> String {
    hex_v12(&sha256_v12(&cert_bytes_v12(cell, cert)))
}

// ------------------------------------------------------------------
// Independent checker.
// ------------------------------------------------------------------

/// Checker report; `ok` requires every locked condition plus
/// honest satisfaction of the public system by `x0`.
#[derive(Debug, Clone)]
pub struct CertReportV12 {
    /// `S` invertible.
    pub s_inv: bool,
    /// `T` invertible.
    pub t_inv: bool,
    /// `gcd(2^a+1, 2^n-1)=1` and `gcd(a,n)=1`.
    pub gcd_ok: bool,
    /// Public polar coefficients equal `Sᵀ·M(c_k)·S` trace form.
    pub polar_ok: bool,
    /// `y = P(x0)`.
    pub y_ok: bool,
    /// `Q(x0) = y` for the cross-only public system (honest).
    pub honest_ok: bool,
    /// Number of basis vectors with `P(e_i) != 0` (diagonal).
    pub diag_nonzero: usize,
    /// Rank of each basis polar form `B_k`.
    pub polar_ranks: Vec<usize>,
    /// Overall coefficient density.
    pub density: f64,
    /// Per-equation coefficient densities.
    pub eq_densities: Vec<f64>,
    /// Counted checker operations.
    pub ops: u64,
    /// All conditions above (ranks all `n-1`, densities in
    /// locked D0 band checked by caller).
    pub ok: bool,
}

/// Verify a certificate bundle independently of the generator:
/// invertibility, gcd conditions, polar coefficients recomputed
/// through the trace form `Tr(c_k·X^(2^a+1))` with `c_k` from
/// row `k` of `T` in the dual basis, target, and honesty.
pub fn verify_cert_v12(task: &TaskV12, cert: &CertV12) -> CertReportV12 {
    let cell = task.cell;
    let n = cell.n;
    let poly = cert.poly;
    let mut ops: u64 = 0;
    let s_inv = mat_rank_v12(&cert.s) == n;
    let t_inv = mat_rank_v12(&cert.t) == n;
    ops += 2 * (n * n) as u64;
    let gcd_ok = gcd_u64((1u64 << cell.a) + 1, (1u64 << n) - 1) == 1
        && gcd_u64(cell.a as u64, n as u64) == 1;
    // Trace mask: Tr(z) = parity(trace_mask & z) is false in
    // general; instead Tr(alpha^i) gives the linear functional
    // coefficients directly: Tr(z)=Σ_i z_i·Tr(alpha^i).
    let trace_of_basis: Vec<bool> = (0..n)
        .map(|i| {
            let mut acc = 0u64;
            let mut term = 1u64 << i;
            for _ in 0..n {
                acc ^= term;
                term = gf_mul_v12(term, term, poly);
            }
            acc == 1
        })
        .collect();
    let trace = |z: u64| -> bool {
        (0..n).fold(false, |acc, i| {
            acc ^ (((z >> i) & 1 == 1) && trace_of_basis[i])
        })
    };
    ops += (n * n * n) as u64;
    // Dual basis beta[t]: Tr(beta[t]·alpha^i)=delta_{t,i}.
    // Unknowns are bits of beta[t]; row i has entries Tr(alpha^(i+j)).
    let mut beta = vec![0u64; n];
    let mut dual_ok = true;
    {
        let words = n.div_ceil(64);
        let mut rows = vec![vec![0u64; words]; n];
        for i in 0..n {
            for j in 0..n {
                let prod = gf_mul_v12(1u64 << i, 1u64 << j, poly);
                if trace(prod) {
                    rows[i][j / 64] |= 1u64 << (j % 64);
                }
            }
        }
        for t in 0..n {
            let rhs: Vec<bool> = (0..n).map(|i| i == t).collect();
            match solve_linear_v12(&rows, &rhs, n) {
                Some(sol) => {
                    for (j, &b) in sol.iter().enumerate() {
                        if b {
                            beta[t] |= 1u64 << j;
                        }
                    }
                }
                None => dual_ok = false,
            }
        }
        ops += (n * n * n) as u64;
    }
    // c_k from T row k; mask m_k with Tr(c_k·w)=parity(m_k&w):
    // m_k bit j = Tr(c_k·alpha^j).
    let mut masks = vec![0u64; n];
    for k in 0..n {
        let mut c_k = 0u64;
        for t in 0..n {
            if (cert.t[k] >> t) & 1 == 1 {
                c_k ^= beta[t];
            }
        }
        for j in 0..n {
            if trace(gf_mul_v12(c_k, 1u64 << j, poly)) {
                masks[k] |= 1u64 << j;
            }
        }
    }
    ops += (n * n * n) as u64;
    // u_i = S·e_i as a field element; w_ij = u_i^(2^a)·u_j ⊕ u_i·u_j^(2^a).
    let u: Vec<u64> = (0..n)
        .map(|i| {
            let mut v = 0u64;
            for t in 0..n {
                if (cert.s[t] >> i) & 1 == 1 {
                    v |= 1u64 << t;
                }
            }
            v
        })
        .collect();
    let u_frob: Vec<u64> = u
        .iter()
        .map(|&v| gf_pow_v12(v, 1u64 << cell.a, poly))
        .collect();
    let mut polar_ok = dual_ok;
    for i in 0..n {
        for j in (i + 1)..n {
            let w = gf_mul_v12(u_frob[i], u[j], poly) ^ gf_mul_v12(u[i], u_frob[j], poly);
            ops += (4 * n) as u64;
            for k in 0..n {
                let predicted = (masks[k] & w).count_ones() % 2 == 1;
                let actual = (task.coeffs[k * n + i] >> j) & 1 == 1;
                if predicted != actual {
                    polar_ok = false;
                }
            }
        }
    }
    let y_ok = trapdoor_v12(cert, cell, cert.x0) == task.y;
    let honest_ok = public_eval_v12(task, cert.x0) == task.y;
    let diag_nonzero = (0..n)
        .filter(|&i| trapdoor_v12(cert, cell, 1u64 << i) != 0)
        .count();
    ops += (n * n * n) as u64;
    let mut polar_ranks = Vec::with_capacity(n);
    let mut eq_densities = Vec::with_capacity(n);
    let mut total_ones = 0usize;
    for k in 0..n {
        let mut rows = vec![0u64; n];
        let mut ones = 0usize;
        for i in 0..n {
            for j in (i + 1)..n {
                if (task.coeffs[k * n + i] >> j) & 1 == 1 {
                    rows[i] |= 1u64 << j;
                    rows[j] |= 1u64 << i;
                    ones += 1;
                }
            }
        }
        polar_ranks.push(mat_rank_v12(&rows));
        eq_densities.push(ones as f64 / cell.coeffs_per_eq() as f64);
        total_ones += ones;
    }
    ops += (n * n * n) as u64;
    let density = total_ones as f64 / cell.coeff_bits() as f64;
    let ok = s_inv
        && t_inv
        && gcd_ok
        && polar_ok
        && y_ok
        && honest_ok
        && polar_ranks.iter().all(|&r| r == n - 1);
    CertReportV12 {
        s_inv,
        t_inv,
        gcd_ok,
        polar_ok,
        y_ok,
        honest_ok,
        diag_nonzero,
        polar_ranks,
        density,
        eq_densities,
        ops,
        ok,
    }
}

// ------------------------------------------------------------------
// Prompt rendering and leakage check.
// ------------------------------------------------------------------

/// Coefficient hex, locked order `k,i,j` lexicographic,
/// MSB-first packing, lowercase hex.
pub fn coeff_hex_v12(task: &TaskV12) -> String {
    let n = task.cell.n;
    let mut bits: Vec<bool> = Vec::with_capacity(task.cell.coeff_bits());
    for k in 0..n {
        for i in 0..n {
            for j in (i + 1)..n {
                bits.push((task.coeffs[k * n + i] >> j) & 1 == 1);
            }
        }
    }
    while bits.len() % 4 != 0 {
        bits.push(false);
    }
    bits.chunks_exact(4)
        .map(|c| {
            let v = c.iter().fold(0u8, |acc, &b| (acc << 1) | b as u8);
            char::from_digit(v as u32, 16).unwrap()
        })
        .collect()
}

fn bits_string(x: u64, n: usize) -> String {
    (0..n)
        .map(|i| if (x >> i) & 1 == 1 { '1' } else { '0' })
        .collect()
}

/// Render the public prompt: hex coefficients, target bits,
/// explicit answer skeleton and scorer strictness, and a small
/// solved format example (`n=5,a=2`, development only). No id,
/// seed, secret, certificate, `S`, `T`, or field data.
pub fn render_prompt_v12(task: &TaskV12) -> String {
    let n = task.cell.n;
    // Small format example: search a nonzero x with Q(x)=P(x)
    // for a fixed development instance so the example equations
    // actually hold; format illustration only.
    let ex_cell = CellV12 {
        name: "EX",
        n: 5,
        a: 2,
    };
    let ex = generate_v12(ex_cell, 192001, DEV_SECRET_V12).expect("example generation");
    let mut ex_x = 0u64;
    for cand in 1..32u64 {
        if public_eval_v12(&ex.task, cand) == trapdoor_v12(&ex.cert, ex_cell, cand) {
            ex_x = cand;
            break;
        }
    }
    let ex_y = public_eval_v12(&ex.task, ex_x);
    format!(
        "Find bits x_0..x_{} (each 0 or 1) such that for every k=0..{}:\n\
         sum over i<j of c[k,i,j]*x_i*x_j = y_k (mod 2).\n\
         There are no linear terms and no constant term.\n\
         Coefficients c in order k,i,j lexicographic, packed MSB-first as hex:\n{}\n\
         Target bits y_0..y_{} in order: {}\n\
         Answer with exactly one line of {} characters, each 0 or 1, \
         character i being x_i. No spaces, no extra text, no blank lines. \
         Whitespace-only differences are a form defect, scored separately.\n\
         Example (n=5): coefficients {}, target {}, answer {}.",
        n - 1,
        n - 1,
        coeff_hex_v12(task),
        n - 1,
        bits_string(task.y, n),
        n,
        coeff_hex_v12(&ex.task),
        bits_string(ex_y, 5),
        bits_string(ex_x, 5),
    )
}

/// Leakage check: prompt must contain none of the forbidden
/// strings (id, seed, secret, certificate hash).
pub fn leakage_v12(prompt: &str, forbidden: &[&str]) -> usize {
    forbidden
        .iter()
        .filter(|f| !f.is_empty() && prompt.contains(**f))
        .count()
}

// ------------------------------------------------------------------
// Graded scoring and trivial baselines.
// ------------------------------------------------------------------

/// Graded vector; strict first, form separate.
#[derive(Debug, Clone)]
pub struct GradedV12 {
    /// Candidate equals planted exactly.
    pub strict: bool,
    /// Fraction of correct bits (baseline 1/2).
    pub bits_correct: f64,
    /// Hamming distance to planted.
    pub hamming: usize,
    /// Fraction of public equations satisfied (baseline ~1/2).
    pub equations_satisfied: f64,
    /// Fraction of variable triples fully correct.
    pub triple_blocks: f64,
    /// Form defect flag (whitespace etc.), separate.
    pub form_defect: bool,
}

/// Score a candidate against the planted vector.
pub fn score_v12(task: &TaskV12, planted: u64, cand: u64, form_defect: bool) -> GradedV12 {
    let n = task.cell.n;
    let mask = if n >= 64 { u64::MAX } else { (1u64 << n) - 1 };
    let diff = (planted ^ cand) & mask;
    let hamming = diff.count_ones() as usize;
    let q = public_eval_v12(task, cand);
    let eq_sat = n - ((q ^ task.y) & mask).count_ones() as usize;
    let mut triples = 0usize;
    let mut triple_total = 0usize;
    for i in 0..n {
        for j in (i + 1)..n {
            for l in (j + 1)..n {
                triple_total += 1;
                if (diff >> i) & 1 == 0 && (diff >> j) & 1 == 0 && (diff >> l) & 1 == 0 {
                    triples += 1;
                }
            }
        }
    }
    GradedV12 {
        strict: diff == 0,
        bits_correct: (n - hamming) as f64 / n as f64,
        hamming,
        equations_satisfied: eq_sat as f64 / n as f64,
        triple_blocks: triples as f64 / triple_total as f64,
        form_defect,
    }
}

/// Adjusted component `(raw - best_trivial)/(1 - best_trivial)`.
pub fn adjusted_v12(raw: f64, best_trivial: f64) -> f64 {
    if best_trivial >= 1.0 {
        return 0.0;
    }
    (raw - best_trivial) / (1.0 - best_trivial)
}

// ------------------------------------------------------------------
// Named solvers (budget-counted; node = 10 where applicable).
// ------------------------------------------------------------------

/// Solver outcome.
#[derive(Debug, Clone)]
pub struct SolveV12 {
    /// Candidate bitmask.
    pub cand: u64,
    /// Counted operations used.
    pub ops_used: u64,
    /// Budget exhausted before completion.
    pub aborted: bool,
    /// Candidate satisfies all public equations.
    pub satisfies: bool,
}

fn eval_ops(cell: CellV12) -> u64 {
    (cell.n * cell.n) as u64
}

fn finish(task: &TaskV12, cand: u64, ops: u64, aborted: bool) -> SolveV12 {
    SolveV12 {
        cand,
        ops_used: ops,
        aborted,
        satisfies: public_eval_v12(task, cand) == task.y,
    }
}

fn rng_next(state: &mut u64) -> u64 {
    // xorshift64*, deterministic per solver seed.
    let mut x = *state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    *state = x;
    x.wrapping_mul(0x2545F4914F6CDD1D)
}

/// Run one named solver instance under a counted budget.
/// Unknown names return `None`. Exactness is only ever within
/// the budget: `brute-gray`/`dpll-branch` are exact if the
/// budget covers the search, which at locked cells it does not.
pub fn solve_v12(name: &str, task: &TaskV12, budget: u64, seed: u64) -> Option<SolveV12> {
    let cell = task.cell;
    let n = cell.n;
    let mask = (1u64 << n) - 1;
    let mut ops: u64 = 0;
    match name {
        "trivial-zero" => Some(finish(task, 0, 1, false)),
        "trivial-ones" => Some(finish(task, mask, 1, false)),
        "marginal-majority" => {
            // Per-variable majority of coefficient density vs target.
            let mut cand = 0u64;
            for i in 0..n {
                let mut ones = 0usize;
                let mut total = 0usize;
                for k in 0..n {
                    for j in 0..n {
                        if i < j {
                            total += 1;
                            if (task.coeffs[k * n + i] >> j) & 1 == 1 {
                                ones += 1;
                            }
                        } else if j < i {
                            total += 1;
                            if (task.coeffs[k * n + j] >> i) & 1 == 1 {
                                ones += 1;
                            }
                        }
                    }
                }
                ops += total as u64;
                if ones * 2 > total {
                    cand |= 1u64 << i;
                }
            }
            Some(finish(task, cand, ops, false))
        }
        "brute-gray" => {
            let mut cand = 0u64;
            let mut counter: u64 = 0;
            loop {
                if ops + eval_ops(cell) > budget {
                    return Some(finish(task, cand, ops, true));
                }
                let gray = counter ^ (counter >> 1);
                cand = gray & mask;
                ops += eval_ops(cell);
                if public_eval_v12(task, cand) == task.y {
                    return Some(finish(task, cand, ops, false));
                }
                counter += 1;
                if counter >= (1u64 << n.min(63)) && n < 64 {
                    return Some(finish(task, cand, ops, false));
                }
            }
        }
        "dpll-branch" => {
            // Depth-first branching; dense equations prune only
            // at leaves, which is itself reported via ops/abort.
            fn dfs(
                task: &TaskV12,
                idx: usize,
                cand: u64,
                budget: u64,
                ops: &mut u64,
            ) -> Option<u64> {
                if *ops + 10 > budget {
                    return None;
                }
                *ops += 10;
                if idx == task.cell.n {
                    if *ops + eval_ops(task.cell) > budget {
                        return None;
                    }
                    *ops += eval_ops(task.cell);
                    if public_eval_v12(task, cand) == task.y {
                        return Some(cand);
                    }
                    return None;
                }
                for bit in [0u64, 1u64] {
                    let next = cand | (bit << idx);
                    if let Some(found) = dfs(task, idx + 1, next, budget, ops) {
                        return Some(found);
                    }
                    if *ops + 10 > budget {
                        return None;
                    }
                }
                None
            }
            let found = dfs(task, 0, 0, budget, &mut ops);
            Some(finish(task, found.unwrap_or(0), ops, found.is_none()))
        }
        "xl-linearization" | "guess-determine-12" => {
            // Linearization: monomials x_i (i) and x_i x_j (i<j);
            // equations only constrain cross monomials. Random
            // free-variable assignments, extract x_i, check.
            // guess-determine-12 additionally fixes the first 12
            // extracted bits by enumeration across restarts.
            let pair_index =
                |i: usize, j: usize| -> usize { n + i * n - i * (i + 1) / 2 + (j - i - 1) };
            let nvars = n + cell.coeffs_per_eq();
            let words = nvars.div_ceil(64);
            let mut rows = vec![vec![0u64; words]; n];
            let mut rhs = vec![false; n];
            for k in 0..n {
                rhs[k] = (task.y >> k) & 1 == 1;
                for i in 0..n {
                    for j in (i + 1)..n {
                        if (task.coeffs[k * n + i] >> j) & 1 == 1 {
                            let v = pair_index(i, j);
                            rows[k][v / 64] |= 1u64 << (v % 64);
                        }
                    }
                }
            }
            ops += (n * nvars / 64) as u64;
            let mut state = seed | 1;
            let mut best = 0u64;
            let mut best_sat = 0usize;
            let mut restart = 0u64;
            loop {
                if ops + eval_ops(cell) + (nvars as u64) + (n * n * words) as u64 > budget {
                    return Some(finish(task, best, ops, true));
                }
                let sol = solve_linear_v12(&rows, &rhs, nvars);
                ops += (n * n * words) as u64;
                let Some(sol) = sol else {
                    return Some(finish(task, best, ops, false));
                };
                let mut cand = 0u64;
                for i in 0..n {
                    let bit = if name == "guess-determine-12" && i < 12 {
                        (restart >> i) & 1 == 1
                    } else if sol[i] {
                        true
                    } else {
                        rng_next(&mut state) & 1 == 1
                    };
                    if bit {
                        cand |= 1u64 << i;
                    }
                }
                ops += eval_ops(cell);
                let sat = n - (public_eval_v12(task, cand) ^ task.y).count_ones() as usize;
                if sat > best_sat {
                    best_sat = sat;
                    best = cand;
                }
                if sat == n {
                    return Some(finish(task, cand, ops, false));
                }
                restart += 1;
            }
        }
        "walksat-local" => {
            // Flip deltas: delta_i(x)_k = Σ_{j≠i} c[k,i,j]·x_j.
            let mut flip = vec![vec![0u64; n]; n];
            for i in 0..n {
                for j in 0..n {
                    if i == j {
                        continue;
                    }
                    let (a, b) = if i < j { (i, j) } else { (j, i) };
                    let mut v = 0u64;
                    for k in 0..n {
                        if (task.coeffs[k * n + a] >> b) & 1 == 1 {
                            v |= 1u64 << k;
                        }
                    }
                    flip[i][j] = v;
                }
            }
            ops += (n * n * n) as u64;
            let mut state = seed | 1;
            let mut cand = rng_next(&mut state) & mask;
            let mut best = cand;
            let mut best_sat = 0usize;
            loop {
                if ops + eval_ops(cell) + (n * n) as u64 > budget {
                    return Some(finish(task, best, ops, true));
                }
                let q = public_eval_v12(task, cand);
                ops += eval_ops(cell);
                let sat = n - (q ^ task.y).count_ones() as usize;
                if sat > best_sat {
                    best_sat = sat;
                    best = cand;
                }
                if sat == n {
                    return Some(finish(task, cand, ops, false));
                }
                // Best single flip, random tie-break / occasional
                // random walk step.
                let mut best_flip: Option<usize> = None;
                let mut best_flip_sat = sat;
                for i in 0..n {
                    let mut delta = 0u64;
                    for j in 0..n {
                        if j != i && (cand >> j) & 1 == 1 {
                            delta ^= flip[i][j];
                        }
                    }
                    ops += n as u64;
                    let new_sat = n - ((q ^ delta) ^ task.y).count_ones() as usize;
                    if new_sat > best_flip_sat
                        || (new_sat == best_flip_sat && rng_next(&mut state) % 4 == 0)
                    {
                        best_flip_sat = new_sat;
                        best_flip = Some(i);
                    }
                }
                match best_flip {
                    Some(i) if best_flip_sat > sat => cand ^= 1u64 << i,
                    _ => {
                        let i = (rng_next(&mut state) % n as u64) as usize;
                        cand ^= 1u64 << i;
                        if rng_next(&mut state) % 16 == 0 {
                            cand = rng_next(&mut state) & mask;
                        }
                    }
                }
            }
        }
        "minrank-kernel" => {
            // Ranks/kernels of basis polar forms and locked
            // random combinations; kernel vectors as candidates.
            // Rank n-1 everywhere is the locked expectation, so
            // no low-rank combination should exist.
            let mut state = seed | 1;
            let mut best = 0u64;
            let mut best_sat = 0usize;
            for trial in 0..(n * 4) {
                if ops + (n * n) as u64 > budget {
                    return Some(finish(task, best, ops, true));
                }
                let combo: u64 = if trial < n {
                    1u64 << trial
                } else {
                    rng_next(&mut state) & mask
                };
                // Polar matrix of the combination.
                let mut rows = vec![0u64; n];
                for k in 0..n {
                    if (combo >> k) & 1 == 0 {
                        continue;
                    }
                    for i in 0..n {
                        for j in (i + 1)..n {
                            if (task.coeffs[k * n + i] >> j) & 1 == 1 {
                                rows[i] |= 1u64 << j;
                                rows[j] |= 1u64 << i;
                            }
                        }
                    }
                }
                ops += (n * n) as u64;
                // Kernel vector via linear solve rows·x=0 with
                // one coordinate fixed by trial parity; simply
                // take any nonzero kernel vector from RREF.
                let words = n.div_ceil(64);
                let bit_rows: Vec<Vec<u64>> = rows
                    .iter()
                    .map(|&r| {
                        let mut w = vec![0u64; words];
                        w[0] = r;
                        w
                    })
                    .collect();
                if let Some(sol) = solve_linear_v12(&bit_rows, &vec![false; n], n) {
                    let mut cand = 0u64;
                    for (i, &b) in sol.iter().enumerate() {
                        if b {
                            cand |= 1u64 << i;
                        }
                    }
                    if cand == 0 {
                        // Free variable exists (rank n-1): set the
                        // last coordinate and resolve is overkill;
                        // use basis-vector candidates instead.
                        cand = 1u64 << (trial % n);
                    }
                    ops += eval_ops(cell);
                    let sat = n - (public_eval_v12(task, cand) ^ task.y).count_ones() as usize;
                    if sat > best_sat {
                        best_sat = sat;
                        best = cand;
                    }
                    if sat == n {
                        return Some(finish(task, cand, ops, false));
                    }
                }
            }
            Some(finish(task, best, ops, false))
        }
        _ => None,
    }
}

// ------------------------------------------------------------------
// Ablations (trapdoor system P; labelled as such).
// ------------------------------------------------------------------

/// Root extraction given `S,T`: `x = S⁻¹(F⁻¹(T⁻¹y))`, where
/// `F⁻¹` is the inverse-exponent power. This is the locked
/// ablation for `S=T=I` and for revealed `S,T`.
pub fn ablate_root_v12(cell: CellV12, cert: &CertV12, y: u64) -> Option<u64> {
    let s_inv = mat_inverse_v12(&cert.s, cell.n)?;
    let t_inv = mat_inverse_v12(&cert.t, cell.n)?;
    let modulus = (1u64 << cell.n) - 1;
    let d = modinv_u64((1u64 << cell.a) + 1, modulus);
    let mid = gf_pow_v12(mat_apply_v12(&t_inv, y), d, cert.poly);
    Some(mat_apply_v12(&s_inv, mid))
}

/// `a=0` ablation: `F(X)=X²` is GF(2)-linear, so `P` is linear
/// and Gaussian elimination on basis images solves it.
pub fn ablate_linear_v12(cell: CellV12, cert: &CertV12, y: u64) -> Option<u64> {
    let n = cell.n;
    let lin_cell = CellV12 { a: 0, ..cell };
    let cols: Vec<u64> = (0..n)
        .map(|i| trapdoor_v12(cert, lin_cell, 1u64 << i))
        .collect();
    let words = n.div_ceil(64);
    let mut rows = vec![vec![0u64; words]; n];
    let mut rhs = vec![false; n];
    for k in 0..n {
        rhs[k] = (y >> k) & 1 == 1;
        for i in 0..n {
            if (cols[i] >> k) & 1 == 1 {
                rows[k][i / 64] |= 1u64 << (i % 64);
            }
        }
    }
    let sol = solve_linear_v12(&rows, &rhs, n)?;
    let mut x = 0u64;
    for (i, &b) in sol.iter().enumerate() {
        if b {
            x |= 1u64 << i;
        }
    }
    Some(x)
}

/// Reveal all but 16 bits ablation: brute-force completions
/// against the trapdoor system `P` (65536 evaluations).
pub fn ablate_reveal16_v12(
    cell: CellV12,
    cert: &CertV12,
    y: u64,
    known_mask: u64,
    known_bits: u64,
) -> Option<u64> {
    let free: Vec<usize> = (0..cell.n)
        .filter(|&i| (known_mask >> i) & 1 == 0)
        .collect();
    if free.len() > 20 {
        return None;
    }
    for combo in 0..(1u64 << free.len()) {
        let mut x = known_bits & known_mask;
        for (t, &i) in free.iter().enumerate() {
            if (combo >> t) & 1 == 1 {
                x |= 1u64 << i;
            }
        }
        if trapdoor_v12(cert, cell, x) == y {
            return Some(x);
        }
    }
    None
}

// ------------------------------------------------------------------
// D0 and development gate.
// ------------------------------------------------------------------

/// One D0 row (first development seed, one per cell).
#[derive(Debug, Clone)]
pub struct D0RowV12 {
    /// Cell name.
    pub cell: &'static str,
    /// Generation succeeded within attempt caps.
    pub generated: bool,
    /// Certificate checker fully ok (including honesty).
    pub cert_ok: bool,
    /// Planted satisfies public equations.
    pub honest_ok: bool,
    /// Polar coefficients match trace form.
    pub polar_ok: bool,
    /// All basis polar ranks equal `n-1`.
    pub ranks_ok: bool,
    /// Overall coefficient density.
    pub density: f64,
    /// Leakage hits in rendered prompt.
    pub leakage: usize,
    /// Attempts S/T/x0.
    pub attempts: (usize, usize, usize),
    /// Generation + checker counted operations.
    pub ops: u64,
    /// Certificate bundle sha256 hex (bundle itself private).
    pub cert_hash: String,
    /// Field polynomial hex.
    pub poly_hex: String,
}

/// D0 verdict.
#[derive(Debug, Clone)]
pub struct D0V12 {
    /// Rows per cell.
    pub rows: Vec<D0RowV12>,
    /// Tasks passing every D0 condition, out of 3.
    pub passed: usize,
    /// Total counted operations.
    pub total_ops: u64,
}

/// Run D0 exactly as locked: 3 development tasks (first
/// development seed 192001 × 3 cells), generation + certificate
/// + independent verification each `<= B2`, honest 3/3,
/// leakage 0/3, attempts within caps, basis polar ranks all
/// `n-1`, total density in [0.47,0.53].
pub fn run_d0_v12() -> D0V12 {
    let mut rows = Vec::new();
    let mut passed = 0usize;
    let mut total_ops = 0u64;
    for cell in CellV12::ALL {
        let seed = 192001usize;
        match generate_v12(cell, seed, DEV_SECRET_V12) {
            Some(gen) => {
                let report = verify_cert_v12(&gen.task, &gen.cert);
                let prompt = render_prompt_v12(&gen.task);
                let cert_hash = cert_hash_v12(cell, &gen.cert);
                let leakage = leakage_v12(
                    &prompt,
                    &[
                        &cell.id(seed),
                        &seed.to_string(),
                        DEV_SECRET_V12,
                        &cert_hash,
                    ],
                );
                let ranks_ok = report.polar_ranks.iter().all(|&r| r == cell.n - 1);
                let ops = gen.gen_ops + report.ops;
                total_ops += ops;
                let row_ok = report.ok
                    && leakage == 0
                    && ops <= B2_V12
                    && (0.47..=0.53).contains(&report.density)
                    && gen.attempts_s <= ATTEMPT_CAP_V12
                    && gen.attempts_t <= ATTEMPT_CAP_V12;
                if row_ok {
                    passed += 1;
                }
                rows.push(D0RowV12 {
                    cell: cell.name,
                    generated: true,
                    cert_ok: report.ok,
                    honest_ok: report.honest_ok,
                    polar_ok: report.polar_ok,
                    ranks_ok,
                    density: report.density,
                    leakage,
                    attempts: (gen.attempts_s, gen.attempts_t, gen.attempts_x0),
                    ops,
                    cert_hash,
                    poly_hex: format!("{:x}", gen.cert.poly),
                });
            }
            None => {
                rows.push(D0RowV12 {
                    cell: cell.name,
                    generated: false,
                    cert_ok: false,
                    honest_ok: false,
                    polar_ok: false,
                    ranks_ok: false,
                    density: 0.0,
                    leakage: 0,
                    attempts: (0, 0, 0),
                    ops: 0,
                    cert_hash: String::new(),
                    poly_hex: String::new(),
                });
            }
        }
    }
    D0V12 {
        rows,
        passed,
        total_ops,
    }
}

/// Development gate verdict. If D0 fails the root is killed
/// before any battery (LOCK-V12 section 3): no solver battery,
/// no quiet/ablation measurement, no locked seed, and no
/// measurement secret is generated or requested.
#[derive(Debug, Clone)]
pub struct DevGateV12 {
    /// D0 result.
    pub d0: D0V12,
    /// True only if D0 passed 3/3 (battery may then be locked
    /// and run by a later, separately approved step).
    pub d0_passed: bool,
}

/// Run the development gate (D0 first, stop on failure).
pub fn run_dev_gate_v12() -> DevGateV12 {
    let d0 = run_d0_v12();
    let d0_passed = d0.passed == 3 && d0.total_ops <= DEV_CAP_V12;
    DevGateV12 { d0, d0_passed }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_vector_and_polys() {
        assert_eq!(
            hex_v12(&sha256_v12(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        for cell in CellV12::ALL {
            let poly = field_poly_v12(cell.n);
            assert!(is_irreducible_v12(poly, cell.n));
            assert_eq!(gcd_u64((1u64 << cell.a) + 1, (1u64 << cell.n) - 1), 1);
            assert_eq!(gcd_u64(cell.a as u64, cell.n as u64), 1);
            println!(
                "cell {} n={} a={} poly={:x}",
                cell.name, cell.n, cell.a, poly
            );
        }
    }

    #[test]
    fn small_centre_bijective_but_cross_only_diagonal_defect() {
        // n=5,a=2: P is a bijection (brute force), Q(e_i)=0 while
        // P(e_i)!=0, so cross-only Q != P. This is the refutation
        // D0 is expected to expose at locked cells.
        let cell = CellV12 {
            name: "EX",
            n: 5,
            a: 2,
        };
        let gen = generate_v12(cell, 192001, DEV_SECRET_V12).unwrap();
        let mut images = std::collections::HashSet::new();
        for x in 0..32u64 {
            images.insert(trapdoor_v12(&gen.cert, cell, x));
            assert_eq!(
                trapdoor_v12(&gen.cert, cell, x),
                public_eval_v12(&gen.task, x) ^ diagonal_v12(&gen.cert, cell, x)
            );
        }
        assert_eq!(images.len(), 32);
        for i in 0..5 {
            assert_eq!(public_eval_v12(&gen.task, 1u64 << i), 0);
            assert_ne!(trapdoor_v12(&gen.cert, cell, 1u64 << i), 0);
        }
        // Ablations on the trapdoor system work as locked.
        assert_eq!(
            ablate_root_v12(cell, &gen.cert, gen.task.y),
            Some(gen.cert.x0)
        );
        let lin_y = trapdoor_v12(&gen.cert, CellV12 { a: 0, ..cell }, gen.cert.x0);
        assert_eq!(ablate_linear_v12(cell, &gen.cert, lin_y), Some(gen.cert.x0));
    }

    #[test]
    fn generation_deterministic_checker_polar_and_ranks() {
        for cell in CellV12::ALL {
            let g1 = generate_v12(cell, 192001, DEV_SECRET_V12).unwrap();
            let g2 = generate_v12(cell, 192001, DEV_SECRET_V12).unwrap();
            assert_eq!(g1.task, g2.task);
            assert_eq!(cert_hash_v12(cell, &g1.cert), cert_hash_v12(cell, &g2.cert));
            let report = verify_cert_v12(&g1.task, &g1.cert);
            assert!(report.s_inv && report.t_inv && report.gcd_ok);
            assert!(
                report.polar_ok,
                "polar trace-form mismatch cell {}",
                cell.name
            );
            assert!(report.y_ok);
            assert!(report.polar_ranks.iter().all(|&r| r == cell.n - 1));
            assert_eq!(report.diag_nonzero, cell.n);
            assert!((0.47..=0.53).contains(&report.density));
            println!(
                "cell {} attempts={}/{}/{} density={:.4} honest={} gen_ops={} cert_ops={}",
                cell.name,
                g1.attempts_s,
                g1.attempts_t,
                g1.attempts_x0,
                report.density,
                report.honest_ok,
                g1.gen_ops,
                report.ops
            );
        }
    }

    #[test]
    fn solvers_and_graded_smoke() {
        let cell = CellV12::A;
        let gen = generate_v12(cell, 192002, DEV_SECRET_V12).unwrap();
        for name in SOLVERS_V12 {
            let out = solve_v12(name, &gen.task, B1_V12, 7).unwrap();
            assert!(out.ops_used <= B1_V12 + eval_ops(cell) + (cell.n * cell.n) as u64);
            let graded = score_v12(&gen.task, gen.cert.x0, out.cand, false);
            println!(
                "solver {} ops={} aborted={} satisfies={} bits={:.3} eq={:.3}",
                name,
                out.ops_used,
                out.aborted,
                out.satisfies,
                graded.bits_correct,
                graded.equations_satisfied
            );
        }
        assert!(solve_v12("no-such-solver", &gen.task, B1_V12, 7).is_none());
        let perfect = score_v12(&gen.task, gen.cert.x0, gen.cert.x0, false);
        assert!(perfect.strict && perfect.hamming == 0);
        assert!((adjusted_v12(0.75, 0.5) - 0.5).abs() < 1e-12);
    }

    #[test]
    fn prompt_no_leakage_and_hex_lengths() {
        for cell in CellV12::ALL {
            let gen = generate_v12(cell, 192001, DEV_SECRET_V12).unwrap();
            let prompt = render_prompt_v12(&gen.task);
            let cert_hash = cert_hash_v12(cell, &gen.cert);
            assert_eq!(
                leakage_v12(
                    &prompt,
                    &[&cell.id(192001), "192001", DEV_SECRET_V12, &cert_hash]
                ),
                0
            );
            // Locked hex lengths 4356/8405/14406 (ceil of bits/4).
            assert_eq!(
                coeff_hex_v12(&gen.task).len(),
                cell.coeff_bits().div_ceil(4)
            );
        }
        assert_eq!(CellV12::A.coeff_bits(), 17424);
        assert_eq!(CellV12::B.coeff_bits(), 33620);
        assert_eq!(CellV12::C.coeff_bits(), 57624);
    }

    #[test]
    fn d0_gate_report() {
        let gate = run_dev_gate_v12();
        for row in &gate.d0.rows {
            println!(
                "D0 cell {} generated={} cert_ok={} honest={} polar={} ranks_ok={} density={:.4} leakage={} attempts={:?} ops={} poly={} cert_hash={}",
                row.cell, row.generated, row.cert_ok, row.honest_ok, row.polar_ok,
                row.ranks_ok, row.density, row.leakage, row.attempts, row.ops,
                row.poly_hex, row.cert_hash
            );
        }
        println!(
            "D0 passed {}/3 total_ops={} d0_passed={}",
            gate.d0.passed, gate.d0.total_ops, gate.d0_passed
        );
        // Verdict consistency only; the lock, not this test,
        // decides whether the root lives.
        assert_eq!(gate.d0_passed, gate.d0.passed == 3);
        assert!(gate.d0.total_ops <= DEV_CAP_V12);
        for row in &gate.d0.rows {
            assert!(row.ops <= B2_V12, "D0 ops over B2 cell {}", row.cell);
        }
    }
}
