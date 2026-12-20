//! Syndrome-coded witness generation over a prime field
//! (local development, 2026-12-19).
//!
//! Construction. Fix a prime `q`, `n < q` variables over `F_q`,
//! and `r` syndrome checks.
//!
//! 1. A witness `w in F_q^n` and strict-lower-triangular
//!    coefficients `a_ij` (`j < i`) are drawn from a seed by the
//!    in-module deterministic PRNG (SplitMix64 + Lemire bounded
//!    sampling; stream order: witness first, then `a_ij` in
//!    row-major order). Changing the stream order changes every
//!    generated puzzle, so it is part of the format.
//! 2. Pinning equations `x_i + sum_{j<i} a_ij x_j = b_i (mod q)`
//!    with `b_i` computed from the witness. The system is unit
//!    lower-triangular, hence has exactly one solution for any
//!    `b`: forward substitution reconstructs it, and two
//!    solutions would differ by a homogeneous solution, which
//!    induction on `i` forces to zero. Uniqueness is therefore
//!    certified by reconstruction, at any `n`, with no search.
//! 3. Vandermonde syndrome checks
//!    `d_k = sum_i (i+1)^k w_i (mod q)`, `k = 0..r-1`.
//!    The evaluation points `1..=n` are distinct and nonzero mod
//!    `q` because `n < q`, so any `s <= r` columns of the check
//!    matrix are linearly independent (a Vandermonde minor).
//!    Consequences, all exact:
//!    - no nonzero vector of weight `<= r` has syndrome zero;
//!    - error patterns of weight `<= floor(r/2)` are uniquely
//!      decodable from their syndrome (the difference of two
//!      would be a kernel vector of weight `<= r`);
//!    - weight `floor(r/2)+1` is NOT uniquely decodable in
//!      general: [`Puzzle::ambiguity_example`] constructs two
//!      distinct errors past the radius with one syndrome
//!      whenever `n > r` (a kernel vector of weight `r+1`
//!      split in two). For even `r` the decoder then
//!      miscorrects to the in-radius half; for odd `r` it
//!      correctly reports that no in-radius pattern fits.
//!
//! Honest limits. The triangular pinning is intentionally easy
//! to reconstruct: this layer certifies a unique witness and
//! corrects bounded errors, it does not by itself create
//! difficulty (that must come from the presentation layer).
//! The seed regenerates the witness, so seed and witness are
//! engine-private and must never be shown to a tested model.
//! Presentation split (2026-12-20, K2a): `a`, `b` and `checks`
//! are scorer-private too — `a`+`b` alone determine the witness
//! exactly by forward substitution, and `checks` alone do once
//! `r >= n` — so [`Puzzle`] itself must never be presented.
//! The only presentable surface is [`PresentedPuzzle`]
//! (`n`/`q`/`r` only, via [`Puzzle::presented`] or the JSON
//! `present` mode). This is in-process API separation, not a
//! cryptographic boundary: code holding a `Puzzle`, a seed, or
//! scorer JSON output holds the witness.
//! Syndrome zero means "in the witness's syndrome class", not
//! "equal to the witness": past distance `r` a different
//! candidate can have syndrome zero (tested below). Decoding
//! searches error supports, so it is capped
//! ([`MAX_DECODE_SUBSETS`]) and refuses larger instances
//! instead of running unbounded.

use engine_text::custom::JsonValue;

/// Largest supported number of variables (the `a_ij` matrix is
/// quadratic in `n`).
pub const MAX_N: usize = 1024;
/// Largest supported number of syndrome checks.
pub const MAX_R: usize = 1024;
/// Cap on error supports searched by [`decode_error`].
pub const MAX_DECODE_SUBSETS: u128 = 1_000_000;
/// Cap on assignments enumerated by [`Puzzle::puncture`] before
/// it falls back to the closed-form count.
pub const MAX_ENUMERATED_ASSIGNMENTS: u128 = 2_000_000;

// ---------------------------------------------------------------------
// Field arithmetic mod q (u128 intermediates: exact for q < 2^64).
// ---------------------------------------------------------------------

fn add_mod(a: u64, b: u64, q: u64) -> u64 {
    ((a as u128 + b as u128) % q as u128) as u64
}
fn sub_mod(a: u64, b: u64, q: u64) -> u64 {
    ((a as u128 + q as u128 - b as u128) % q as u128) as u64
}
fn mul_mod(a: u64, b: u64, q: u64) -> u64 {
    ((a as u128 * b as u128) % q as u128) as u64
}
fn pow_mod(mut base: u64, mut exp: u64, q: u64) -> u64 {
    let mut acc = 1 % q;
    base %= q;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mul_mod(acc, base, q);
        }
        base = mul_mod(base, base, q);
        exp >>= 1;
    }
    acc
}
/// Inverse mod prime `q`. `None` for 0. Extended Euclid when
/// `q` fits in `i64` (the common case, and much faster than
/// Fermat exponentiation inside the decoder's inner loop);
/// Fermat otherwise.
fn inv_mod(a: u64, q: u64) -> Option<u64> {
    let a = a % q;
    if a == 0 {
        return None;
    }
    if q <= i64::MAX as u64 {
        let (mut t, mut new_t) = (0i128, 1i128);
        let (mut r, mut new_r) = (q as i128, a as i128);
        while new_r != 0 {
            let quot = r / new_r;
            (t, new_t) = (new_t, t - quot * new_t);
            (r, new_r) = (new_r, r - quot * new_r);
        }
        if r != 1 {
            return None;
        }
        return Some(t.rem_euclid(q as i128) as u64);
    }
    Some(pow_mod(a, q - 2, q))
}

/// Deterministic primality for all `u64` (Miller-Rabin with the
/// known 7-base set for `< 2^64`, after small-prime trial
/// division). Exact, not probabilistic, on this domain.
pub fn is_prime(q: u64) -> bool {
    if q < 2 {
        return false;
    }
    for p in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if q == p {
            return true;
        }
        if q.is_multiple_of(p) {
            return false;
        }
    }
    let d = q - 1;
    let s = d.trailing_zeros();
    let d = d >> s;
    // Deterministic for q < 2^64 (Jaeschke / Sorenson-Webster set).
    for a in [2u64, 325, 9375, 28178, 450775, 9780504, 1795265022] {
        let a = a % q;
        if a == 0 {
            continue;
        }
        let mut x = pow_mod(a, d, q);
        if x == 1 || x == q - 1 {
            continue;
        }
        let mut composite = true;
        for _ in 1..s {
            x = mul_mod(x, x, q);
            if x == q - 1 {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }
    true
}

fn validate_params(n: usize, q: u64, r: usize) -> Result<(), String> {
    if n == 0 || n > MAX_N {
        return Err(format!("n must be in 1..={MAX_N}, got {n}"));
    }
    if r > MAX_R {
        return Err(format!("r must be in 0..={MAX_R}, got {r}"));
    }
    if !is_prime(q) {
        return Err(format!("q must be prime, got {q}"));
    }
    if (n as u64) >= q {
        return Err(format!(
            "need n < q so evaluation points 1..=n are distinct and nonzero mod q, got n={n} q={q}"
        ));
    }
    Ok(())
}

fn validate_vector(name: &str, v: &[u64], len: usize, q: u64) -> Result<(), String> {
    if v.len() != len {
        return Err(format!("{name} must have length {len}, got {}", v.len()));
    }
    if let Some(x) = v.iter().find(|&&x| x >= q) {
        return Err(format!("{name} entry {x} is not in F_{q}"));
    }
    Ok(())
}

// ---------------------------------------------------------------------
// Deterministic PRNG (SplitMix64 stream, Lemire bounded sampling).
// ---------------------------------------------------------------------

struct SplitMix64 {
    state: u64,
}
impl SplitMix64 {
    fn new(seed: u64) -> Self {
        SplitMix64 {
            state: seed ^ 0x9e37_79b9_7f4a_7c15,
        }
    }
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    /// Uniform in `0..bound` (Lemire; rejection keeps it exact,
    /// no modulo bias).
    fn below(&mut self, bound: u64) -> u64 {
        debug_assert!(bound > 0);
        let mut x = self.next_u64();
        let mut m = x as u128 * bound as u128;
        let mut lo = m as u64;
        if lo < bound {
            let threshold = bound.wrapping_neg() % bound;
            while lo < threshold {
                x = self.next_u64();
                m = x as u128 * bound as u128;
                lo = m as u64;
            }
        }
        (m >> 64) as u64
    }
}

// ---------------------------------------------------------------------
// Puzzle types.
// ---------------------------------------------------------------------

/// A syndrome-coded puzzle: unit lower-triangular pinning
/// equations plus Vandermonde syndrome checks.
///
/// **Scorer-private: never present this type to a tested
/// model.** Although it carries no seed and no witness field,
/// `a`+`b` determine the witness exactly by forward
/// substitution (and `checks` alone determine it once
/// `r >= n`), so presenting a `Puzzle` hands over the answer
/// (K2a exact-recovery hazard, reproduced 50/50 before this
/// split). The presentable surface is [`PresentedPuzzle`],
/// obtained via [`Puzzle::presented`]. Accordingly `a`, `b`
/// and `checks` are private fields with no public accessors,
/// and `Debug` redacts them; the scoring methods
/// (`reconstruct`, `accepts`, `syndrome`, `correct`, ...) are
/// scorer-side API for whoever legitimately holds a `Puzzle`.
#[derive(Clone, PartialEq, Eq)]
pub struct Puzzle {
    /// Number of variables.
    pub n: usize,
    /// Prime field modulus.
    pub q: u64,
    /// Number of syndrome checks.
    pub r: usize,
    /// Strict-lower-triangular coefficients: `a[i]` has length
    /// `i`, `a[i][j]` multiplies `x_j` in equation `i`. The
    /// diagonal coefficient is implicitly 1. Scorer-private.
    a: Vec<Vec<u64>>,
    /// Right-hand sides of the pinning equations.
    /// Scorer-private: with `a`, determines the witness.
    b: Vec<u64>,
    /// Syndrome checks `d_k = sum_i (i+1)^k w_i`, `k = 0..r-1`,
    /// computed from the witness at generation time.
    /// Scorer-private: determines the witness once `r >= n`.
    checks: Vec<u64>,
}

impl std::fmt::Debug for Puzzle {
    /// Redacted: `a`/`b`/`checks` determine the witness, so
    /// they must not leak through formatting/logging either.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Puzzle")
            .field("n", &self.n)
            .field("q", &self.q)
            .field("r", &self.r)
            .field("a", &"<redacted>")
            .field("b", &"<redacted>")
            .field("checks", &"<redacted>")
            .finish()
    }
}

/// The only part of a syndrome puzzle that may be presented
/// to a tested model: the public shape parameters. Carries
/// no `a`, `b`, `checks`, seed or witness, so it does not
/// determine the witness (all `q^n` vectors remain possible
/// for the same presented view). It is also not by itself a
/// task: the presentation layer must supply the actual task
/// content, under its own uniqueness/shortcut audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PresentedPuzzle {
    /// Number of variables.
    pub n: usize,
    /// Prime field modulus.
    pub q: u64,
    /// Number of syndrome checks held by the scorer.
    pub r: usize,
}

impl PresentedPuzzle {
    /// Unique-decoding radius `floor(r/2)` of the scorer's
    /// checks (public parameter arithmetic, no check values).
    pub fn decoding_radius(&self) -> usize {
        self.r / 2
    }
}

/// Output of [`generate`]: the scorer-private puzzle plus the
/// engine-private seed and witness. Seed and witness
/// regenerate each other; none of the three may be shown to a
/// tested model — present [`GeneratedPuzzle::presented`]
/// instead. `Debug` redacts seed and witness.
#[derive(Clone, PartialEq, Eq)]
pub struct GeneratedPuzzle {
    /// Generation seed (engine-private).
    pub seed: u64,
    /// The scorer-private puzzle (never present it; see
    /// [`Puzzle`] and [`GeneratedPuzzle::presented`]).
    pub puzzle: Puzzle,
    /// The unique witness (engine-private).
    pub witness: Vec<u64>,
}

impl std::fmt::Debug for GeneratedPuzzle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("GeneratedPuzzle")
            .field("seed", &"<redacted>")
            .field("puzzle", &self.puzzle)
            .field("witness", &"<redacted>")
            .finish()
    }
}

impl GeneratedPuzzle {
    /// The presentable view of this generated puzzle
    /// (`n`/`q`/`r` only; see [`PresentedPuzzle`]).
    pub fn presented(&self) -> PresentedPuzzle {
        self.puzzle.presented()
    }
}

/// Certificate returned by [`Puzzle::verify_unique`].
/// Scorer-private: `reconstructed` is the witness itself.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UniquenessCertificate {
    /// The reconstructed unique solution (the witness;
    /// scorer-private, never present it).
    pub reconstructed: Vec<u64>,
    /// Always true on success; inconsistency is an `Err`.
    pub unique: bool,
    /// How uniqueness was established.
    pub method: String,
}

/// How a puncture count was obtained.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PunctureMethod {
    /// Every assignment in `F_q^n` was enumerated and tested.
    Enumeration,
    /// Closed form: `n-1` independent equations in `n`
    /// unknowns over `F_q` leave a 1-dimensional affine space.
    Formula,
}

/// Result of [`Puzzle::puncture`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PunctureReport {
    /// Index of the removed pinning equation.
    pub index: usize,
    /// Solutions of the remaining pinning equations: exactly
    /// `q`. The syndrome checks are a redundant verification
    /// layer and are not part of this count; see
    /// `with_checks_solution_count` for the count when they are
    /// retained as constraints.
    pub solution_count: u128,
    /// Enumeration or formula.
    pub method: PunctureMethod,
    /// Assignments enumerated (0 on the formula path).
    pub enumerated_assignments: u128,
    /// Solutions of the punctured pinning system that also
    /// satisfy all syndrome checks: 1, `q`, or 0 (0 only for an
    /// inconsistent puzzle), computed exactly from the
    /// punctured system's direction vector.
    pub with_checks_solution_count: u128,
}

/// Two distinct error patterns past the decoding radius with
/// the same syndrome: the refutation of unique decoding beyond
/// `floor(r/2)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AmbiguityExample {
    /// First error pattern.
    pub error_a: Vec<u64>,
    /// Second error pattern, different from `error_a`.
    pub error_b: Vec<u64>,
    /// Their shared syndrome.
    pub syndrome: Vec<u64>,
    /// Hamming weight of `error_a`.
    pub weight_a: usize,
    /// Hamming weight of `error_b`.
    pub weight_b: usize,
}

/// Weakening probe: what breaks, and by exactly how much, when
/// parts of the construction are removed. See
/// [`Puzzle::attack_probe`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AttackProbe {
    /// Unique-decoding radius `floor(r/2)`.
    pub decoding_radius: usize,
    /// Smallest weight of a nonzero syndrome-zero vector
    /// (`r+1`), or `None` when `r >= n` and the checks are
    /// injective (no nonzero kernel vector at all).
    pub min_undetectable_weight: Option<usize>,
    /// Solutions of the checks alone form an affine space of
    /// dimension `n - min(n, r)`; this is that exponent of `q`.
    pub checks_only_solution_exponent: usize,
    /// Solutions after removing any one pinning equation
    /// (checks excluded): exactly `q`.
    pub punctured_pinning_solutions: u128,
    /// Per-index solution count when one pinning equation is
    /// removed but the checks are retained.
    pub punctured_with_checks_counts: Vec<u128>,
    /// Decoding radius if one check is dropped (`r >= 1`).
    pub weakened_radius_r_minus_1: Option<usize>,
    /// Past-radius ambiguity, when `n > r`.
    pub ambiguity: Option<AmbiguityExample>,
    /// Plain-language limits of the construction.
    pub notes: Vec<String>,
}

/// Vandermonde checks of a vector: `d_k = sum_i (i+1)^k y_i
/// mod q` for `k = 0..r-1`.
pub fn vandermonde_checks(q: u64, r: usize, y: &[u64]) -> Result<Vec<u64>, String> {
    if r > MAX_R {
        return Err(format!("r must be in 0..={MAX_R}, got {r}"));
    }
    if y.is_empty() {
        return Err("y must be non-empty: checks of an empty vector are empty evidence".into());
    }
    if !is_prime(q) {
        return Err(format!("q must be prime, got {q}"));
    }
    if (y.len() as u64) >= q && !y.is_empty() {
        return Err("need len(y) < q for distinct evaluation points".into());
    }
    validate_vector("y", y, y.len(), q)?;
    Ok(checks_unchecked(q, r, y))
}

/// [`vandermonde_checks`] without re-validating primality or
/// entries; internal callers have already validated. (Re-running
/// Miller-Rabin per candidate made the decoder's inner loop
/// orders of magnitude slower for no safety gain.)
fn checks_unchecked(q: u64, r: usize, y: &[u64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(r);
    // Powers (i+1)^k updated incrementally per row.
    let mut powers = vec![1u64; y.len()];
    for _k in 0..r {
        let mut acc = 0u64;
        for (i, &yi) in y.iter().enumerate() {
            acc = add_mod(acc, mul_mod(powers[i], yi, q), q);
            powers[i] = mul_mod(powers[i], (i as u64 + 1) % q, q);
        }
        out.push(acc);
    }
    out
}

/// Generate a puzzle and its witness from a seed.
///
/// Stream order (part of the format): witness entries first,
/// then `a_ij` row-major over `j < i`. `b_i` and the checks are
/// computed from the witness, so the witness satisfies every
/// equation by construction.
pub fn generate(seed: u64, n: usize, q: u64, r: usize) -> Result<GeneratedPuzzle, String> {
    validate_params(n, q, r)?;
    let mut rng = SplitMix64::new(seed);
    let witness: Vec<u64> = (0..n).map(|_| rng.below(q)).collect();
    let mut a: Vec<Vec<u64>> = Vec::with_capacity(n);
    for i in 0..n {
        a.push((0..i).map(|_| rng.below(q)).collect());
    }
    let mut b = Vec::with_capacity(n);
    for i in 0..n {
        let mut acc = witness[i];
        for j in 0..i {
            acc = add_mod(acc, mul_mod(a[i][j], witness[j], q), q);
        }
        b.push(acc);
    }
    let checks = checks_unchecked(q, r, &witness);
    Ok(GeneratedPuzzle {
        seed,
        puzzle: Puzzle {
            n,
            q,
            r,
            a,
            b,
            checks,
        },
        witness,
    })
}

impl Puzzle {
    /// Structural validation: prime `q`, `n < q`, shapes, and
    /// every entry in `F_q`. A manually built or tampered
    /// puzzle must pass this before any claim is made about it.
    pub fn validate(&self) -> Result<(), String> {
        validate_params(self.n, self.q, self.r)?;
        if self.a.len() != self.n {
            return Err(format!("a must have {} rows, got {}", self.n, self.a.len()));
        }
        for (i, row) in self.a.iter().enumerate() {
            validate_vector(&format!("a[{i}]"), row, i, self.q)?;
        }
        validate_vector("b", &self.b, self.n, self.q)?;
        validate_vector("checks", &self.checks, self.r, self.q)?;
        Ok(())
    }

    /// Unique-decoding radius `floor(r/2)`.
    pub fn decoding_radius(&self) -> usize {
        self.r / 2
    }

    /// The presentable view of this puzzle: `n`/`q`/`r` only,
    /// with no `a`/`b`/`checks`. This (plus whatever task
    /// content the presentation layer adds under its own
    /// audit) is the only syndrome-puzzle data that may be
    /// shown to a tested model; `self` stays scorer-side.
    pub fn presented(&self) -> PresentedPuzzle {
        PresentedPuzzle {
            n: self.n,
            q: self.q,
            r: self.r,
        }
    }

    /// Forward substitution on the unit lower-triangular
    /// system: `x_i = b_i - sum_{j<i} a_ij x_j`. Always succeeds
    /// on a valid puzzle; the result is the only assignment
    /// satisfying the pinning equations.
    pub fn reconstruct(&self) -> Result<Vec<u64>, String> {
        self.validate()?;
        let mut x = vec![0u64; self.n];
        for i in 0..self.n {
            let mut acc = self.b[i];
            for j in 0..i {
                acc = sub_mod(acc, mul_mod(self.a[i][j], x[j], self.q), self.q);
            }
            x[i] = acc;
        }
        Ok(x)
    }

    /// Certify uniqueness by triangular reconstruction, and
    /// check the reconstructed solution also satisfies the
    /// syndrome checks. If it does not, no assignment satisfies
    /// pinning + checks together (the pinning solution is
    /// unique), so the puzzle is inconsistent and this is an
    /// `Err`, never a "unique" claim.
    pub fn verify_unique(&self) -> Result<UniquenessCertificate, String> {
        let reconstructed = self.reconstruct()?;
        let checks = checks_unchecked(self.q, self.r, &reconstructed);
        if checks != self.checks {
            return Err(
                "inconsistent puzzle: unique pinning solution does not satisfy the syndrome checks"
                    .into(),
            );
        }
        Ok(UniquenessCertificate {
            reconstructed,
            unique: true,
            method: "unit lower-triangular forward substitution; homogeneous system forces zero by induction on i, and the reconstruction satisfies all syndrome checks".into(),
        })
    }

    /// Does `y` satisfy every pinning equation and every
    /// syndrome check? Equivalent to `y` being the unique
    /// solution, but checked directly equation by equation.
    pub fn accepts(&self, y: &[u64]) -> Result<bool, String> {
        self.validate()?;
        validate_vector("candidate", y, self.n, self.q)?;
        for i in 0..self.n {
            let mut acc = y[i];
            for j in 0..i {
                acc = add_mod(acc, mul_mod(self.a[i][j], y[j], self.q), self.q);
            }
            if acc != self.b[i] {
                return Ok(false);
            }
        }
        Ok(checks_unchecked(self.q, self.r, y) == self.checks)
    }

    /// Syndrome of a candidate: `checks(y) - checks(witness)`.
    /// Zero for the witness; for `y = w + e` it equals the
    /// check matrix applied to the error `e`, which is what
    /// [`Puzzle::decode_error`] inverts. Zero alone does not
    /// prove `y == w` past distance `r` (see module docs).
    pub fn syndrome(&self, y: &[u64]) -> Result<Vec<u64>, String> {
        self.validate()?;
        validate_vector("candidate", y, self.n, self.q)?;
        let cy = checks_unchecked(self.q, self.r, y);
        Ok(cy
            .iter()
            .zip(&self.checks)
            .map(|(&u, &v)| sub_mod(u, v, self.q))
            .collect())
    }

    /// Decode an error pattern of weight `<= floor(r/2)` from
    /// its syndrome. See [`decode_error`].
    pub fn decode_error(&self, syndrome: &[u64]) -> Result<Vec<u64>, String> {
        self.validate()?;
        decode_error(self.n, self.q, self.r, syndrome)
    }

    /// Correct a candidate within the decoding radius:
    /// `y - decode(syndrome(y))`. Errors when no error pattern
    /// of weight `<= floor(r/2)` explains the syndrome.
    pub fn correct(&self, y: &[u64]) -> Result<Vec<u64>, String> {
        let s = self.syndrome(y)?;
        let e = self.decode_error(&s)?;
        Ok(y.iter()
            .zip(&e)
            .map(|(&yi, &ei)| sub_mod(yi, ei, self.q))
            .collect())
    }

    /// Remove pinning equation `index` and count solutions of
    /// the remaining pinning system: exactly `q` (one free
    /// parameter), by enumeration when `q^n` is small enough
    /// and by the rank formula otherwise. The syndrome checks
    /// are excluded from this count (they are the redundant
    /// layer); `with_checks_solution_count` in the report
    /// gives the exact count when they are retained.
    pub fn puncture(&self, index: usize) -> Result<PunctureReport, String> {
        self.validate()?;
        if index >= self.n {
            return Err(format!(
                "puncture index {index} out of range for n={}",
                self.n
            ));
        }
        // q^n with early cap.
        let mut total: u128 = 1;
        let mut enumerable = true;
        for _ in 0..self.n {
            total = match total.checked_mul(self.q as u128) {
                Some(v) if v <= MAX_ENUMERATED_ASSIGNMENTS => v,
                _ => {
                    enumerable = false;
                    break;
                }
            };
        }
        let (solution_count, method, enumerated) = if enumerable {
            let mut count: u128 = 0;
            let mut digits = vec![0u64; self.n];
            for _ in 0..total {
                let ok = (0..self.n).filter(|&i| i != index).all(|i| {
                    let mut acc = digits[i];
                    for j in 0..i {
                        acc = add_mod(acc, mul_mod(self.a[i][j], digits[j], self.q), self.q);
                    }
                    acc == self.b[i]
                });
                if ok {
                    count += 1;
                }
                // Increment base-q counter.
                for d in digits.iter_mut() {
                    *d += 1;
                    if *d < self.q {
                        break;
                    }
                    *d = 0;
                }
            }
            (count, PunctureMethod::Enumeration, total)
        } else {
            (self.q as u128, PunctureMethod::Formula, 0)
        };
        Ok(PunctureReport {
            index,
            solution_count,
            method,
            enumerated_assignments: enumerated,
            with_checks_solution_count: self.punctured_with_checks_count(index)?,
        })
    }

    /// Exact count for punctured pinning + retained checks.
    /// The punctured solutions are `x_p + t*v`, `t in F_q`,
    /// where `v` is the direction vector (`v_index = 1`,
    /// earlier entries 0, later entries forced by the
    /// homogeneous equations) and `x_p` is the particular
    /// solution with `x_index = 0`. The checks impose
    /// `t * Hv = d - H x_p`: one solution if `Hv != 0`, else
    /// `q` or 0 according as the right side vanishes.
    fn punctured_with_checks_count(&self, index: usize) -> Result<u128, String> {
        let mut v = vec![0u64; self.n];
        v[index] = 1 % self.q;
        for i in index + 1..self.n {
            let mut acc = 0u64;
            for j in index..i {
                acc = add_mod(acc, mul_mod(self.a[i][j], v[j], self.q), self.q);
            }
            v[i] = sub_mod(0, acc, self.q);
        }
        let mut xp = vec![0u64; self.n];
        for i in 0..self.n {
            if i == index {
                xp[i] = 0;
                continue;
            }
            let mut acc = self.b[i];
            for j in 0..i {
                acc = sub_mod(acc, mul_mod(self.a[i][j], xp[j], self.q), self.q);
            }
            xp[i] = acc;
        }
        let hv = checks_unchecked(self.q, self.r, &v);
        if hv.iter().any(|&x| x != 0) {
            return Ok(1);
        }
        let hxp = checks_unchecked(self.q, self.r, &xp);
        if hxp == self.checks {
            Ok(self.q as u128)
        } else {
            Ok(0)
        }
    }

    /// Construct two distinct error patterns past the decoding
    /// radius with the same syndrome, when `n > r`: a kernel
    /// vector of weight exactly `r+1` on the first `r+1`
    /// coordinates (all entries forced nonzero, else a smaller
    /// kernel vector would exist), split into two errors whose
    /// difference is that vector. Weights are
    /// `floor((r+1)/2)` and `ceil((r+1)/2)`; at least one
    /// exceeds `floor(r/2)`, and for odd `r` both do.
    /// `Ok(None)` when `r >= n`: the checks are then injective
    /// and no such pair exists.
    pub fn ambiguity_example(&self) -> Result<Option<AmbiguityExample>, String> {
        self.validate()?;
        if self.r >= self.n {
            return Ok(None);
        }
        let r = self.r;
        let mut v = vec![0u64; self.n];
        v[0] = 1 % self.q;
        if r >= 1 {
            // Solve sum_{i=1..r} (i+1)^k v_i = -1 for k=0..r-1.
            let matrix: Vec<Vec<u64>> = (0..r)
                .map(|k| {
                    (1..=r)
                        .map(|i| pow_mod(i as u64 + 1, k as u64, self.q))
                        .collect()
                })
                .collect();
            let rhs = vec![sub_mod(0, 1, self.q); r];
            let sol = solve_linear_mod(&matrix, &rhs, self.q)
                .ok_or("internal: Vandermonde system unexpectedly singular")?;
            v[1..=r].copy_from_slice(&sol);
        }
        if v[..=r].contains(&0) {
            return Err("internal: kernel vector has a zero entry on its support".into());
        }
        debug_assert!(checks_unchecked(self.q, r, &v).iter().all(|&x| x == 0));
        let split = r.div_ceil(2);
        let mut error_a = vec![0u64; self.n];
        let mut error_b = vec![0u64; self.n];
        for i in 0..=r {
            if i < split {
                error_a[i] = v[i];
            } else {
                error_b[i] = sub_mod(0, v[i], self.q);
            }
        }
        let syndrome = checks_unchecked(self.q, r, &error_a);
        Ok(Some(AmbiguityExample {
            weight_a: error_a.iter().filter(|&&x| x != 0).count(),
            weight_b: error_b.iter().filter(|&&x| x != 0).count(),
            error_a,
            error_b,
            syndrome,
        }))
    }

    /// Weakening probe: exact counts for removing one pinning
    /// equation (with and without the checks), dropping to the
    /// checks alone, dropping one check, and the past-radius
    /// ambiguity. This is the attack surface stated as numbers,
    /// not adjectives.
    pub fn attack_probe(&self) -> Result<AttackProbe, String> {
        self.validate()?;
        let mut with_checks = Vec::with_capacity(self.n);
        for i in 0..self.n {
            with_checks.push(self.punctured_with_checks_count(i)?);
        }
        Ok(AttackProbe {
            decoding_radius: self.decoding_radius(),
            min_undetectable_weight: if self.r < self.n {
                Some(self.r + 1)
            } else {
                None
            },
            checks_only_solution_exponent: self.n - self.n.min(self.r),
            punctured_pinning_solutions: self.q as u128,
            punctured_with_checks_counts: with_checks,
            weakened_radius_r_minus_1: if self.r >= 1 {
                Some((self.r - 1) / 2)
            } else {
                None
            },
            ambiguity: self.ambiguity_example()?,
            notes: vec![
                "triangular pinning reconstructs in O(n^2) by design: uniqueness certificate, not hardness".into(),
                "seed regenerates the witness; seed and witness are engine-private".into(),
                "syndrome zero proves equality only within distance r of the witness".into(),
                "decoding is exact up to floor(r/2) errors and not beyond; see ambiguity example".into(),
            ],
        })
    }
}

/// Free-function form of [`Puzzle::verify_unique`].
pub fn verify_unique(puzzle: &Puzzle) -> Result<UniquenessCertificate, String> {
    puzzle.verify_unique()
}

/// Solve a square linear system over `F_q` by Gauss-Jordan
/// elimination. `None` iff singular.
fn solve_linear_mod(matrix: &[Vec<u64>], rhs: &[u64], q: u64) -> Option<Vec<u64>> {
    let s = rhs.len();
    if matrix.len() != s || matrix.iter().any(|row| row.len() != s) {
        return None;
    }
    let mut aug: Vec<Vec<u64>> = matrix
        .iter()
        .zip(rhs)
        .map(|(row, &b)| {
            let mut r = row.clone();
            r.push(b);
            r
        })
        .collect();
    for col in 0..s {
        let pivot = (col..s).find(|&row| !aug[row][col].is_multiple_of(q))?;
        aug.swap(col, pivot);
        let inv = inv_mod(aug[col][col], q)?;
        for entry in aug[col].iter_mut().take(s + 1).skip(col) {
            *entry = mul_mod(*entry, inv, q);
        }
        for row in 0..s {
            if row != col && aug[row][col] != 0 {
                let factor = aug[row][col];
                for j in col..=s {
                    let sub = mul_mod(factor, aug[col][j], q);
                    aug[row][j] = sub_mod(aug[row][j], sub, q);
                }
            }
        }
    }
    Some((0..s).map(|i| aug[i][s]).collect())
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// `C(n, s)`, but stops and returns `cap + 1` once the value
/// exceeds `cap` (exact below the cap; gcd reduction keeps
/// intermediates equal to true binomial coefficients).
fn binom_capped(n: usize, s: usize, cap: u128) -> u128 {
    let s = s.min(n - s);
    let mut res: u128 = 1;
    for i in 0..s {
        let num = (n - i) as u128;
        let den = (i + 1) as u128;
        let g = gcd_u128(res, den);
        res /= g;
        let num = num / (den / g);
        if res > cap / num {
            return cap + 1;
        }
        res *= num;
        if res > cap {
            return cap + 1;
        }
    }
    res
}

/// Next `s`-subset of `0..n` in lexicographic order.
fn next_combination(combo: &mut [usize], n: usize) -> bool {
    let s = combo.len();
    for i in (0..s).rev() {
        if combo[i] < n - s + i {
            combo[i] += 1;
            for j in i + 1..s {
                combo[j] = combo[j - 1] + 1;
            }
            return true;
        }
    }
    false
}

/// Uniquely decode an error pattern of weight `<= floor(r/2)`
/// from its syndrome over `F_q`.
///
/// Method, as specified: search error supports of size
/// `0..=floor(r/2)`; for each support solve the Vandermonde
/// system formed by the first `s` syndrome equations
/// (`sum_j (i_j+1)^k e_{i_j} = syndrome_k`, `k = 0..s-1`,
/// invertible since the points `i_j+1` are distinct and
/// nonzero mod `q`); keep solutions with all coefficients
/// nonzero (exact support) that verify against all `r`
/// syndrome equations. Theory guarantees at most one such
/// pattern; finding two is reported as an ambiguity error
/// rather than silently picking one, and finding none is an
/// error (the true error is past the radius, or the syndrome
/// is not from an in-radius error). Support search is capped
/// at [`MAX_DECODE_SUBSETS`]; larger instances are refused.
pub fn decode_error(n: usize, q: u64, r: usize, syndrome: &[u64]) -> Result<Vec<u64>, String> {
    validate_params(n, q, r)?;
    validate_vector("syndrome", syndrome, r, q)?;
    let t = (r / 2).min(n);
    let mut subsets: u128 = 0;
    for s in 0..=t {
        subsets += binom_capped(n, s, MAX_DECODE_SUBSETS);
        if subsets > MAX_DECODE_SUBSETS {
            return Err(format!(
                "decode support search exceeds cap of {MAX_DECODE_SUBSETS} subsets (n={n}, radius={}); refusing unbounded search",
                r / 2
            ));
        }
    }
    // Power table powers[k][i] = (i+1)^k for k < t, built once
    // instead of exponentiating per support.
    let mut powers: Vec<Vec<u64>> = vec![vec![1u64; n]];
    for k in 1..t {
        let prev = &powers[k - 1];
        powers.push(
            prev.iter()
                .enumerate()
                .map(|(i, &p)| mul_mod(p, i as u64 + 1, q))
                .collect(),
        );
    }
    let mut candidates: Vec<Vec<u64>> = Vec::new();
    for s in 0..=t {
        if s == 0 {
            if syndrome.iter().all(|&x| x == 0) {
                candidates.push(vec![0u64; n]);
            }
            continue;
        }
        let mut combo: Vec<usize> = (0..s).collect();
        loop {
            // Vandermonde system from the first s equations.
            let matrix: Vec<Vec<u64>> = (0..s)
                .map(|k| combo.iter().map(|&i| powers[k][i]).collect())
                .collect();
            if let Some(coeffs) = solve_linear_mod(&matrix, &syndrome[..s], q) {
                if coeffs.iter().all(|&c| c != 0) {
                    let mut e = vec![0u64; n];
                    for (&i, &c) in combo.iter().zip(&coeffs) {
                        e[i] = c;
                    }
                    if checks_unchecked(q, r, &e) == syndrome && !candidates.contains(&e) {
                        candidates.push(e);
                    }
                }
            }
            if !next_combination(&mut combo, n) {
                break;
            }
        }
    }
    match candidates.len() {
        1 => Ok(candidates.pop().unwrap()),
        0 => Err(format!(
            "no error pattern of weight <= {} explains this syndrome",
            r / 2
        )),
        k => Err(format!(
            "ambiguous syndrome: {k} error patterns of weight <= {} explain it (theory says impossible for n<q prime; inputs must be inconsistent)",
            r / 2
        )),
    }
}

// ---------------------------------------------------------------------
// JSON entry point, in the style of thinking_trace.rs.
// ---------------------------------------------------------------------

fn js(s: &str) -> String {
    engine_core::json_str(s)
}
fn arr_json(v: &[u64]) -> String {
    format!(
        "[{}]",
        v.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(",")
    )
}
fn matrix_json(m: &[Vec<u64>]) -> String {
    format!(
        "[{}]",
        m.iter()
            .map(|row| arr_json(row))
            .collect::<Vec<_>>()
            .join(",")
    )
}
/// Strict optional integer field: absent is `Ok(None)`, but a
/// present field of the wrong type, a negative or fractional
/// value, or a float too large to name an exact integer
/// (> 2^53 - 1, where float64 stops distinguishing integers)
/// is a loud error, never a silent default or saturation.
fn get_u64(input: &JsonValue, key: &str) -> Result<Option<u64>, String> {
    match input.get(key) {
        None => Ok(None),
        Some(JsonValue::Int(s)) => s
            .parse::<u64>()
            .map(Some)
            .map_err(|_| format!("\"{key}\" must be a non-negative integer")),
        Some(JsonValue::Float(f))
            if f.is_finite() && *f >= 0.0 && f.fract() == 0.0 && *f <= 9_007_199_254_740_991.0 =>
        {
            Ok(Some(*f as u64))
        }
        Some(_) => Err(format!("\"{key}\" must be a non-negative integer")),
    }
}
fn get_usize(input: &JsonValue, key: &str) -> Result<Option<usize>, String> {
    match get_u64(input, key)? {
        None => Ok(None),
        Some(v) => usize::try_from(v)
            .map(Some)
            .map_err(|_| format!("\"{key}\" is too large")),
    }
}
/// Reject duplicate object keys anywhere in the input (the
/// parser's last-wins lookup would otherwise let a second
/// `mode`/`headline` silently override the first) and any
/// forged `headline`/`unique_ideal_proven` flag with a
/// non-false value, at any nesting level.
fn scan_input(v: &JsonValue) -> Result<(), String> {
    match v {
        JsonValue::Obj(pairs) => {
            for (i, (k, val)) in pairs.iter().enumerate() {
                if pairs[..i].iter().any(|(prev, _)| prev == k) {
                    return Err(format!("duplicate key \"{k}\" in input"));
                }
                if (k == "headline" || k == "unique_ideal_proven")
                    && !matches!(val, JsonValue::Bool(false))
                {
                    return Err(format!(
                        "forged \"{k}\" flag: syndrome witness output is never headline"
                    ));
                }
                scan_input(val)?;
            }
            Ok(())
        }
        JsonValue::Arr(items) => items.iter().try_for_each(scan_input),
        _ => Ok(()),
    }
}
fn parse_u64_array(v: Option<&JsonValue>, name: &str) -> Result<Vec<u64>, String> {
    match v {
        Some(JsonValue::Arr(items)) => items
            .iter()
            .map(|item| match item {
                JsonValue::Int(s) => s
                    .parse::<u64>()
                    .map_err(|_| format!("{name} entries must be non-negative integers")),
                _ => Err(format!("{name} entries must be non-negative integers")),
            })
            .collect(),
        _ => Err(format!("needs \"{name}\" array")),
    }
}
fn parse_puzzle(v: &JsonValue) -> Result<Puzzle, String> {
    let a = match v.get("a") {
        Some(JsonValue::Arr(rows)) => rows
            .iter()
            .map(|row| parse_u64_array(Some(row), "a"))
            .collect::<Result<Vec<_>, _>>()?,
        _ => return Err("puzzle needs \"a\" array of arrays".into()),
    };
    let puzzle = Puzzle {
        n: get_usize(v, "n")?.ok_or("puzzle needs \"n\"")?,
        q: get_u64(v, "q")?.ok_or("puzzle needs \"q\"")?,
        r: get_usize(v, "r")?.ok_or("puzzle needs \"r\"")?,
        a,
        b: parse_u64_array(v.get("b"), "b")?,
        checks: parse_u64_array(v.get("checks"), "checks")?,
    };
    puzzle.validate()?;
    Ok(puzzle)
}
/// Scorer-private serialization: carries `a`/`b`/`checks`,
/// which determine the witness. Never present this output;
/// use [`presented_json`] for anything a tested model sees.
fn puzzle_json(p: &Puzzle) -> String {
    format!(
        "{{\"n\":{},\"q\":{},\"r\":{},\"a\":{},\"b\":{},\"checks\":{}}}",
        p.n,
        p.q,
        p.r,
        matrix_json(&p.a),
        arr_json(&p.b),
        arr_json(&p.checks)
    )
}
/// Presentable serialization: `n`/`q`/`r` and the decoding
/// radius only — no `a`/`b`/`checks`/seed/witness.
fn presented_json(p: &PresentedPuzzle) -> String {
    format!(
        "{{\"n\":{},\"q\":{},\"r\":{},\"decoding_radius\":{}}}",
        p.n,
        p.q,
        p.r,
        p.decoding_radius()
    )
}
/// Puzzle from an explicit scorer-private `"puzzle"` object
/// (carrying `a`/`b`/`checks`; input side of the scorer
/// boundary, never model-facing), else regenerated from
/// `seed`/`n`/`q`/`r` (witness discarded).
fn puzzle_from_input(input: &JsonValue) -> Result<Puzzle, String> {
    if let Some(p) = input.get("puzzle") {
        if ["seed", "n", "q", "r"]
            .iter()
            .any(|k| input.get(k).is_some())
        {
            return Err(
                "ambiguous input: give either \"puzzle\" or \"seed\"/\"n\"/\"q\"/\"r\", not both"
                    .into(),
            );
        }
        return parse_puzzle(p);
    }
    let seed =
        get_u64(input, "seed")?.ok_or("needs \"puzzle\" object or \"seed\"/\"n\"/\"q\"/\"r\"")?;
    let n = get_usize(input, "n")?.ok_or("needs \"n\"")?;
    let q = get_u64(input, "q")?.ok_or("needs \"q\"")?;
    let r = get_usize(input, "r")?.ok_or("needs \"r\"")?;
    Ok(generate(seed, n, q, r)?.puzzle)
}

/// JSON modes: `generate` (seed/n/q/r, optional
/// `include_witness` default true), `present`,
/// `verify_unique`, `syndrome` (candidate), `decode`
/// (syndrome, or candidate to correct), `puncture` (index),
/// `attack`. Non-generate modes take an explicit
/// scorer-private `"puzzle"` object or regenerate from
/// seed/n/q/r.
///
/// Privacy: every mode's output is scorer-private except
/// `present`, whose output carries only `n`/`q`/`r` and the
/// decoding radius and is the only output that may be shown
/// to a tested model. In particular `generate` with
/// `include_witness: true` (the default) emits seed, witness
/// and the full `a`/`b`/`checks` puzzle; with
/// `include_witness: false` it emits the presented view
/// instead of the puzzle (before 2026-12-20 it still emitted
/// `a`/`b`/`checks`, which determine the witness exactly).
/// `verify_unique` emits the reconstructed witness.
pub fn syndrome_witness_from_json(input: &JsonValue) -> Result<String, String> {
    if !matches!(input, JsonValue::Obj(_)) {
        return Err("input must be a JSON object".into());
    }
    scan_input(input)?;
    let mode = match input.get("mode") {
        None => "generate",
        Some(v) => v.as_str().ok_or("\"mode\" must be a string")?,
    };
    match mode {
        "generate" => {
            let seed = get_u64(input, "seed")?.unwrap_or(1);
            let n = get_usize(input, "n")?.unwrap_or(12);
            let q = get_u64(input, "q")?.unwrap_or(101);
            let r = get_usize(input, "r")?.unwrap_or(6);
            let include_witness = match input.get("include_witness") {
                None => true,
                Some(JsonValue::Bool(b)) => *b,
                Some(_) => return Err("\"include_witness\" must be a boolean".into()),
            };
            let g = generate(seed, n, q, r)?;
            let cert = g.puzzle.verify_unique()?;
            Ok(format!(
                "{{\"mode\":\"generate\",\"headline\":false,\"seed\":{},\"witness_private\":true,\"decoding_radius\":{},\"unique\":{},\"certificate\":{},{}{}}}",
                if include_witness {
                    seed.to_string()
                } else {
                    "null".to_string()
                },
                g.puzzle.decoding_radius(),
                cert.unique,
                js(&cert.method),
                // Withholding the witness must also withhold
                // a/b/checks (they determine it exactly): emit
                // the presented view instead of the puzzle.
                // The include_witness=true bytes are unchanged.
                if include_witness {
                    format!("\"puzzle\":{}", puzzle_json(&g.puzzle))
                } else {
                    format!("\"presented\":{}", presented_json(&g.presented()))
                },
                if include_witness {
                    format!(",\"witness\":{}", arr_json(&g.witness))
                } else {
                    String::new()
                },
            ))
        }
        "present" => {
            // The only model-facing output: n/q/r + radius.
            let p = puzzle_from_input(input)?;
            Ok(format!(
                "{{\"mode\":\"present\",\"headline\":false,\"presented\":{}}}",
                presented_json(&p.presented())
            ))
        }
        "verify_unique" => {
            let p = puzzle_from_input(input)?;
            let cert = p.verify_unique()?;
            Ok(format!(
                "{{\"mode\":\"verify_unique\",\"unique\":{},\"reconstructed\":{},\"certificate\":{}}}",
                cert.unique,
                arr_json(&cert.reconstructed),
                js(&cert.method)
            ))
        }
        "syndrome" => {
            let p = puzzle_from_input(input)?;
            let candidate = parse_u64_array(input.get("candidate"), "candidate")?;
            let s = p.syndrome(&candidate)?;
            Ok(format!(
                "{{\"mode\":\"syndrome\",\"syndrome\":{},\"syndrome_zero\":{},\"accepted\":{}}}",
                arr_json(&s),
                s.iter().all(|&x| x == 0),
                p.accepts(&candidate)?
            ))
        }
        "decode" => {
            if input.get("candidate").is_some() && input.get("syndrome").is_some() {
                return Err(
                    "ambiguous decode input: give \"candidate\" or \"syndrome\", not both"
                        .into(),
                );
            }
            let p = puzzle_from_input(input)?;
            if let Some(candidate_v) = input.get("candidate") {
                let candidate = parse_u64_array(Some(candidate_v), "candidate")?;
                let s = p.syndrome(&candidate)?;
                return Ok(match p.decode_error(&s) {
                    Ok(e) => {
                        let corrected: Vec<u64> = candidate
                            .iter()
                            .zip(&e)
                            .map(|(&y, &ei)| sub_mod(y, ei, p.q))
                            .collect();
                        format!(
                            "{{\"mode\":\"decode\",\"decoded\":true,\"syndrome\":{},\"error\":{},\"corrected\":{},\"corrected_accepted\":{}}}",
                            arr_json(&s),
                            arr_json(&e),
                            arr_json(&corrected),
                            p.accepts(&corrected)?
                        )
                    }
                    Err(e) => format!(
                        "{{\"mode\":\"decode\",\"decoded\":false,\"syndrome\":{},\"error\":{}}}",
                        arr_json(&s),
                        js(&e)
                    ),
                });
            }
            let syndrome = parse_u64_array(input.get("syndrome"), "syndrome")?;
            validate_vector("syndrome", &syndrome, p.r, p.q)?;
            Ok(match p.decode_error(&syndrome) {
                Ok(e) => format!(
                    "{{\"mode\":\"decode\",\"decoded\":true,\"error\":{},\"weight\":{}}}",
                    arr_json(&e),
                    e.iter().filter(|&&x| x != 0).count()
                ),
                Err(e) => format!(
                    "{{\"mode\":\"decode\",\"decoded\":false,\"error\":{}}}",
                    js(&e)
                ),
            })
        }
        "puncture" => {
            let p = puzzle_from_input(input)?;
            let index = get_usize(input, "index")?.ok_or("puncture needs \"index\"")?;
            let rep = p.puncture(index)?;
            Ok(format!(
                "{{\"mode\":\"puncture\",\"index\":{},\"solution_count\":{},\"method\":{},\"enumerated_assignments\":{},\"with_checks_solution_count\":{},\"note\":\"solution_count is the punctured pinning system (checks excluded); with_checks_solution_count retains the checks\"}}",
                rep.index,
                rep.solution_count,
                js(match rep.method {
                    PunctureMethod::Enumeration => "enumeration",
                    PunctureMethod::Formula => "formula",
                }),
                rep.enumerated_assignments,
                rep.with_checks_solution_count
            ))
        }
        "attack" => {
            let p = puzzle_from_input(input)?;
            let probe = p.attack_probe()?;
            let ambiguity = match &probe.ambiguity {
                Some(amb) => format!(
                    "{{\"error_a\":{},\"error_b\":{},\"syndrome\":{},\"weight_a\":{},\"weight_b\":{}}}",
                    arr_json(&amb.error_a),
                    arr_json(&amb.error_b),
                    arr_json(&amb.syndrome),
                    amb.weight_a,
                    amb.weight_b
                ),
                None => "null".to_string(),
            };
            Ok(format!(
                "{{\"mode\":\"attack\",\"decoding_radius\":{},\"min_undetectable_weight\":{},\"checks_only_solution_exponent\":{},\"punctured_pinning_solutions\":{},\"punctured_with_checks_counts\":[{}],\"weakened_radius_r_minus_1\":{},\"ambiguity\":{},\"notes\":[{}]}}",
                probe.decoding_radius,
                probe
                    .min_undetectable_weight
                    .map(|v| v.to_string())
                    .unwrap_or_else(|| "null".into()),
                probe.checks_only_solution_exponent,
                probe.punctured_pinning_solutions,
                probe
                    .punctured_with_checks_counts
                    .iter()
                    .map(|v| v.to_string())
                    .collect::<Vec<_>>()
                    .join(","),
                probe
                    .weakened_radius_r_minus_1
                    .map(|v| v.to_string())
                    .unwrap_or_else(|| "null".into()),
                ambiguity,
                probe.notes.iter().map(|n| js(n)).collect::<Vec<_>>().join(",")
            ))
        }
        other => Err(format!(
            "unknown syndrome_witness mode {other}: use generate, present, verify_unique, syndrome, decode, puncture, attack"
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn weight(v: &[u64]) -> usize {
        v.iter().filter(|&&x| x != 0).count()
    }
    /// Random error of exact weight `w` from a deterministic stream.
    fn random_error(rng: &mut SplitMix64, n: usize, q: u64, w: usize) -> Vec<u64> {
        let mut idx: Vec<usize> = (0..n).collect();
        for i in 0..w {
            let j = i + (rng.below((n - i) as u64) as usize);
            idx.swap(i, j);
        }
        let mut e = vec![0u64; n];
        for &i in &idx[..w] {
            e[i] = 1 + rng.below(q - 1);
        }
        e
    }
    fn add_vec(y: &[u64], e: &[u64], q: u64) -> Vec<u64> {
        y.iter().zip(e).map(|(&a, &b)| add_mod(a, b, q)).collect()
    }

    #[test]
    fn prime_validation_exact_including_pseudoprimes() {
        for p in [2u64, 3, 5, 7, 13, 101, 65537, 2305843009213693951] {
            assert!(is_prime(p), "{p}");
        }
        // 561 Carmichael; 3215031751 strong pseudoprime to bases
        // 2,3,5,7; both must be rejected.
        for c in [0u64, 1, 4, 9, 15, 561, 3215031751, u64::MAX] {
            assert!(!is_prime(c), "{c}");
        }
        assert!(generate(1, 4, 15, 2).is_err(), "composite q");
        assert!(generate(1, 13, 13, 2).is_err(), "n >= q");
        assert!(generate(1, 0, 13, 2).is_err(), "n = 0");
        assert!(generate(1, 4, 13, MAX_R + 1).is_err(), "r too large");
    }

    #[test]
    fn generate_deterministic_unique_and_accepted() {
        let g1 = generate(42, 12, 101, 6).unwrap();
        let g2 = generate(42, 12, 101, 6).unwrap();
        assert_eq!(g1, g2, "same seed, same puzzle and witness");
        let g3 = generate(43, 12, 101, 6).unwrap();
        assert_ne!(g1.witness, g3.witness);
        assert!(g1.puzzle.accepts(&g1.witness).unwrap());
        let cert = g1.puzzle.verify_unique().unwrap();
        assert!(cert.unique);
        assert_eq!(cert.reconstructed, g1.witness);
        // Any single-coordinate mutation is rejected.
        for i in 0..g1.puzzle.n {
            let mut y = g1.witness.clone();
            y[i] = add_mod(y[i], 1, g1.puzzle.q);
            assert!(!g1.puzzle.accepts(&y).unwrap(), "mutation at {i}");
        }
        // Tampered checks: inconsistent, never "unique".
        let mut bad = g1.puzzle.clone();
        bad.checks[0] = add_mod(bad.checks[0], 1, bad.q);
        assert!(bad.verify_unique().is_err());
        // Tampered coefficient shape / out-of-field entry.
        let mut bad2 = g1.puzzle.clone();
        bad2.a[3].push(1);
        assert!(bad2.validate().is_err());
        let mut bad3 = g1.puzzle.clone();
        bad3.b[0] = bad3.q;
        assert!(bad3.validate().is_err());
    }

    #[test]
    fn fuzz_unique_reconstruction_many_seeds_and_sizes() {
        for seed in 0..200u64 {
            let n = 1 + (seed as usize % 24);
            let q = [29u64, 101, 1009][(seed % 3) as usize];
            let r = (seed as usize) % 9;
            let g = generate(seed.wrapping_mul(2654435761), n, q, r).unwrap();
            assert_eq!(g.puzzle.reconstruct().unwrap(), g.witness, "seed {seed}");
            assert!(g.puzzle.verify_unique().unwrap().unique, "seed {seed}");
            assert_eq!(
                g.puzzle.syndrome(&g.witness).unwrap(),
                vec![0u64; r],
                "seed {seed}"
            );
        }
        // Large n: reconstruction is O(n^2), no search.
        let g = generate(7, 512, 1009, 16).unwrap();
        assert_eq!(g.puzzle.reconstruct().unwrap(), g.witness);
    }

    #[test]
    fn fuzz_decode_exact_up_to_radius() {
        // (n, q, r, seeds): radii 3, 2, 2, 4. Fewer seeds at
        // radius 4: each decode searches 2517 supports.
        for (n, q, r, seeds) in [
            (12usize, 13u64, 6usize, 120u64),
            (10, 101, 5, 120),
            (8, 17, 4, 120),
            (16, 101, 8, 25),
        ] {
            let t = r / 2;
            for seed in 0..seeds {
                let g = generate(seed * 7919 + n as u64, n, q, r).unwrap();
                let mut rng = SplitMix64::new(seed ^ 0xabcdef);
                for w in 0..=t {
                    let e = random_error(&mut rng, n, q, w);
                    assert_eq!(weight(&e), w);
                    let y = add_vec(&g.witness, &e, q);
                    let s = g.puzzle.syndrome(&y).unwrap();
                    // Syndrome depends only on the error.
                    assert_eq!(s, vandermonde_checks(q, r, &e).unwrap());
                    let decoded = g.puzzle.decode_error(&s).unwrap();
                    assert_eq!(decoded, e, "n={n} q={q} r={r} seed={seed} w={w}");
                    assert_eq!(g.puzzle.correct(&y).unwrap(), g.witness);
                }
            }
        }
    }

    #[test]
    fn syndrome_zero_iff_correct_within_distance_r() {
        let (n, q, r) = (12usize, 101u64, 6usize);
        let g = generate(99, n, q, r).unwrap();
        let mut rng = SplitMix64::new(12345);
        for w in 1..=r {
            for _ in 0..40 {
                let e = random_error(&mut rng, n, q, w);
                let y = add_vec(&g.witness, &e, q);
                let s = g.puzzle.syndrome(&y).unwrap();
                assert!(s.iter().any(|&x| x != 0), "weight {w} must be detected");
            }
        }
        // Refutation past distance r: a weight-(r+1) kernel
        // vector gives syndrome zero for a wrong candidate.
        let amb = g.puzzle.ambiguity_example().unwrap().unwrap();
        let kernel: Vec<u64> = amb
            .error_a
            .iter()
            .zip(&amb.error_b)
            .map(|(&a, &b)| sub_mod(a, b, q))
            .collect();
        assert_eq!(weight(&kernel), r + 1);
        let y = add_vec(&g.witness, &kernel, q);
        assert_ne!(y, g.witness);
        assert_eq!(g.puzzle.syndrome(&y).unwrap(), vec![0u64; r]);
        assert!(!g.puzzle.accepts(&y).unwrap(), "pinning still rejects it");
    }

    #[test]
    fn ambiguity_past_radius_even_and_odd_r() {
        // Even r=4, radius 2: weights 2 and 3 share a syndrome;
        // the decoder returns the weight-2 pattern even if the
        // true error was the weight-3 one (miscorrection).
        let g = generate(5, 10, 101, 4).unwrap();
        let amb = g.puzzle.ambiguity_example().unwrap().unwrap();
        assert_eq!((amb.weight_a, amb.weight_b), (2, 3));
        assert_ne!(amb.error_a, amb.error_b);
        assert_eq!(
            vandermonde_checks(101, 4, &amb.error_b).unwrap(),
            amb.syndrome
        );
        assert_eq!(g.puzzle.decode_error(&amb.syndrome).unwrap(), amb.error_a);
        // Odd r=5, radius 2: both weights 3; no in-radius
        // pattern fits, decoder must refuse.
        let g = generate(5, 10, 101, 5).unwrap();
        let amb = g.puzzle.ambiguity_example().unwrap().unwrap();
        assert_eq!((amb.weight_a, amb.weight_b), (3, 3));
        assert!(g.puzzle.decode_error(&amb.syndrome).is_err());
        // r >= n: checks injective, no ambiguity exists.
        let g = generate(5, 6, 101, 6).unwrap();
        assert!(g.puzzle.ambiguity_example().unwrap().is_none());
        let probe = g.puzzle.attack_probe().unwrap();
        assert_eq!(probe.min_undetectable_weight, None);
        assert_eq!(probe.checks_only_solution_exponent, 0);
    }

    #[test]
    fn puncture_count_is_exactly_q_enumeration_and_formula() {
        // Small: q^n = 5^4 = 625, enumerated.
        let g = generate(11, 4, 5, 2).unwrap();
        for i in 0..4 {
            let rep = g.puzzle.puncture(i).unwrap();
            assert_eq!(rep.solution_count, 5, "index {i}");
            assert_eq!(rep.method, PunctureMethod::Enumeration);
            assert_eq!(rep.enumerated_assignments, 625);
            assert!(matches!(rep.with_checks_solution_count, 1 | 5));
        }
        // Puncturing the last equation with checks retained:
        // direction is e_{n-1}, whose check column is nonzero
        // for r >= 1, so exactly 1 solution remains.
        assert_eq!(g.puzzle.puncture(3).unwrap().with_checks_solution_count, 1);
        // Large: formula path.
        let g = generate(11, 20, 101, 6).unwrap();
        for i in [0usize, 7, 19] {
            let rep = g.puzzle.puncture(i).unwrap();
            assert_eq!(rep.solution_count, 101, "index {i}");
            assert_eq!(rep.method, PunctureMethod::Formula);
            assert_eq!(rep.enumerated_assignments, 0);
        }
        assert!(g.puzzle.puncture(20).is_err());
        // Fuzz: every index, several shapes, count is q.
        // (Each puncture enumerates 7^6 assignments, so the
        // seed count is kept modest.)
        for seed in 0..15u64 {
            let g = generate(seed, 6, 7, 3).unwrap();
            for i in 0..6 {
                assert_eq!(g.puzzle.puncture(i).unwrap().solution_count, 7);
            }
        }
    }

    #[test]
    fn attack_probe_numbers() {
        let g = generate(3, 12, 101, 6).unwrap();
        let probe = g.puzzle.attack_probe().unwrap();
        assert_eq!(probe.decoding_radius, 3);
        assert_eq!(probe.min_undetectable_weight, Some(7));
        assert_eq!(probe.checks_only_solution_exponent, 6);
        assert_eq!(probe.punctured_pinning_solutions, 101);
        assert_eq!(probe.punctured_with_checks_counts.len(), 12);
        assert!(probe
            .punctured_with_checks_counts
            .iter()
            .all(|&c| c == 1 || c == 101));
        assert_eq!(probe.weakened_radius_r_minus_1, Some(2));
        assert!(probe.ambiguity.is_some());
    }

    #[test]
    fn edge_r_zero_and_one_detect_but_do_not_correct() {
        // r=0: no checks, radius 0, only the zero error decodes.
        let g = generate(1, 6, 101, 0).unwrap();
        assert_eq!(g.puzzle.decode_error(&[]).unwrap(), vec![0u64; 6]);
        let amb = g.puzzle.ambiguity_example().unwrap().unwrap();
        assert_eq!((amb.weight_a, amb.weight_b), (0, 1));
        // r=1: single errors are detected (nonzero syndrome)
        // but radius is 0, so decoding refuses.
        let g = generate(1, 6, 101, 1).unwrap();
        let mut e = vec![0u64; 6];
        e[2] = 5;
        let s = vandermonde_checks(101, 1, &e).unwrap();
        assert_ne!(s, vec![0]);
        assert!(g.puzzle.decode_error(&s).is_err());
        let amb = g.puzzle.ambiguity_example().unwrap().unwrap();
        assert_eq!((amb.weight_a, amb.weight_b), (1, 1));
        assert_eq!(
            vandermonde_checks(101, 1, &amb.error_a).unwrap(),
            vandermonde_checks(101, 1, &amb.error_b).unwrap()
        );
    }

    #[test]
    fn decode_rejects_bad_inputs_and_unbounded_search() {
        let g = generate(1, 10, 101, 4).unwrap();
        assert!(g.puzzle.decode_error(&[0, 0, 0]).is_err(), "wrong length");
        assert!(
            g.puzzle.decode_error(&[0, 0, 0, 101]).is_err(),
            "entry >= q"
        );
        assert!(
            decode_error(10, 100, 4, &[0, 0, 0, 0]).is_err(),
            "composite q"
        );
        // Radius 20 over n=200: support search is astronomically
        // over the cap and must be refused, not run.
        let err = decode_error(200, 211, 40, &vec![0u64; 40]).unwrap_err();
        assert!(err.contains("cap"), "{err}");
        // Candidate validation.
        assert!(g.puzzle.syndrome(&[0u64; 9]).is_err());
        let mut y = g.witness.clone();
        y[0] = 101;
        assert!(g.puzzle.syndrome(&y).is_err());
    }

    #[test]
    fn large_prime_field_arithmetic() {
        // q = 2^61 - 1 (Mersenne prime): products need u128.
        let q = 2305843009213693951u64;
        let g = generate(9, 8, q, 4).unwrap();
        assert_eq!(g.puzzle.reconstruct().unwrap(), g.witness);
        let mut rng = SplitMix64::new(77);
        for _ in 0..30 {
            let e = random_error(&mut rng, 8, q, 2);
            let y = add_vec(&g.witness, &e, q);
            assert_eq!(g.puzzle.correct(&y).unwrap(), g.witness);
        }
    }

    #[test]
    fn binom_capped_exact_below_cap() {
        assert_eq!(binom_capped(10, 3, 1_000_000), 120);
        assert_eq!(binom_capped(12, 6, 1_000_000), 924);
        assert_eq!(binom_capped(200, 20, 1_000_000), 1_000_001);
        assert_eq!(binom_capped(5, 0, 10), 1);
        assert_eq!(binom_capped(5, 5, 10), 1);
    }

    #[test]
    fn json_modes_round_trip() {
        let input =
            JsonValue::parse(r#"{"mode":"generate","seed":42,"n":12,"q":101,"r":6}"#).unwrap();
        let out = syndrome_witness_from_json(&input).unwrap();
        assert!(out.contains("\"unique\":true"), "{out}");
        assert!(out.contains("\"decoding_radius\":3"), "{out}");
        assert!(out.contains("\"witness\":["), "{out}");
        // Witness withheld on request, seed withheld with it.
        let input = JsonValue::parse(
            r#"{"mode":"generate","seed":42,"n":12,"q":101,"r":6,"include_witness":false}"#,
        )
        .unwrap();
        let out = syndrome_witness_from_json(&input).unwrap();
        assert!(!out.contains("\"witness\":["), "{out}");
        assert!(out.contains("\"seed\":null"), "{out}");

        // Explicit-puzzle round trip: take the puzzle object
        // from generate output, decode a corrupted candidate.
        let g = generate(42, 12, 101, 6).unwrap();
        let mut y = g.witness.clone();
        y[3] = add_mod(y[3], 7, 101);
        y[9] = add_mod(y[9], 50, 101);
        let input = JsonValue::parse(&format!(
            "{{\"mode\":\"decode\",\"puzzle\":{},\"candidate\":{}}}",
            puzzle_json(&g.puzzle),
            arr_json(&y)
        ))
        .unwrap();
        let out = syndrome_witness_from_json(&input).unwrap();
        assert!(out.contains("\"decoded\":true"), "{out}");
        assert!(out.contains("\"corrected_accepted\":true"), "{out}");
        assert!(
            out.contains(&format!("\"corrected\":{}", arr_json(&g.witness))),
            "{out}"
        );

        for (mode_json, needle) in [
            (
                r#"{"mode":"verify_unique","seed":42,"n":12,"q":101,"r":6}"#,
                "\"unique\":true",
            ),
            (
                r#"{"mode":"puncture","seed":42,"n":12,"q":101,"r":6,"index":0}"#,
                "\"solution_count\":101",
            ),
            (
                r#"{"mode":"attack","seed":42,"n":12,"q":101,"r":6}"#,
                "\"min_undetectable_weight\":7",
            ),
            (
                r#"{"mode":"syndrome","seed":42,"n":12,"q":101,"r":6,"candidate":[0,0,0,0,0,0,0,0,0,0,0,0]}"#,
                "\"syndrome\":[",
            ),
        ] {
            let input = JsonValue::parse(mode_json).unwrap();
            let out = syndrome_witness_from_json(&input).unwrap();
            assert!(out.contains(needle), "{mode_json} -> {out}");
        }
        // Past-radius syndrome via JSON: decoded:false, not an error.
        let g5 = generate(5, 10, 101, 5).unwrap();
        let amb = g5.puzzle.ambiguity_example().unwrap().unwrap();
        let input = JsonValue::parse(&format!(
            "{{\"mode\":\"decode\",\"seed\":5,\"n\":10,\"q\":101,\"r\":5,\"syndrome\":{}}}",
            arr_json(&amb.syndrome)
        ))
        .unwrap();
        let out = syndrome_witness_from_json(&input).unwrap();
        assert!(out.contains("\"decoded\":false"), "{out}");
        // Unknown mode and composite q are errors.
        let input = JsonValue::parse(r#"{"mode":"nope"}"#).unwrap();
        assert!(syndrome_witness_from_json(&input).is_err());
        let input = JsonValue::parse(r#"{"mode":"generate","seed":1,"n":4,"q":15,"r":2}"#).unwrap();
        assert!(syndrome_witness_from_json(&input).is_err());
    }
}

#[cfg(test)]
mod audit_tests {
    use super::*;
    use engine_text::custom::JsonValue;

    fn j(s: &str) -> JsonValue {
        JsonValue::parse(s).unwrap()
    }

    #[test]
    fn audit_json_present_but_invalid_fields_are_loud() {
        for bad in [
            r#"{"mode":"generate","n":"bad"}"#,
            r#"{"mode":"generate","q":12.9}"#,
            r#"{"mode":"generate","seed":-1}"#,
            r#"{"mode":123}"#,
            r#"{"mode":"generate","include_witness":"false"}"#,
            r#"{"mode":"generate","include_witness":0}"#,
            r#"{"mode":"generate","headline":true}"#,
            r#"{"mode":"generate","headline":true,"headline":false}"#,
            r#"{"mode":"verify_unique","mode":"generate","seed":1}"#,
            r#"{"mode":"generate","seed":9007199254740993.0}"#,
            r#"{"mode":"generate","seed":1.8446744073709552e19}"#,
            r#"{"mode":"generate","n":1e999}"#,
            r#"{"mode":"verify_unique","puzzle":{"n":1,"q":101,"r":0,"a":[[]],"b":[5],"checks":[],"headline":true}}"#,
            r#"{"mode":"attack","seed":9,"n":4,"q":101,"r":2,"puzzle":{"n":1,"q":101,"r":0,"a":[[]],"b":[5],"checks":[]}}"#,
        ] {
            assert!(syndrome_witness_from_json(&j(bad)).is_err(), "{bad}");
        }
        // Absent fields still default; explicit false hides witness.
        let out = syndrome_witness_from_json(&j(r#"{"mode":"generate","include_witness":false}"#))
            .unwrap();
        assert!(!out.contains("\"witness\":"));
        assert!(out.contains("\"headline\":false"));
        // Decode with both candidate and syndrome is ambiguous.
        let g = generate(1, 4, 101, 2).unwrap();
        let inp = format!(
            r#"{{"mode":"decode","seed":1,"n":4,"q":101,"r":2,"candidate":{:?},"syndrome":[1,1]}}"#,
            g.witness
        );
        assert!(syndrome_witness_from_json(&j(&inp)).is_err());
    }

    #[test]
    fn audit_degenerate_checks_and_ambiguity() {
        assert!(vandermonde_checks(101, MAX_R + 1, &[1]).is_err());
        assert!(vandermonde_checks(101, 6, &[]).is_err());
    }
}

#[cfg(test)]
mod presentation_split_tests {
    use super::*;
    use engine_text::custom::JsonValue;

    fn j(s: &str) -> JsonValue {
        JsonValue::parse(s).unwrap()
    }

    /// Regression (K2a, 2026-12-20): before the split, the
    /// documented-as-presentable `Puzzle` carried public
    /// `a`/`b`/`checks` and exact witness recovery from the
    /// presented data alone succeeded 50/50 (external probe).
    /// The presented view must carry only `n`/`q`/`r`: two
    /// different witnesses share one presented view, so the
    /// view cannot determine the witness.
    #[test]
    fn presented_view_does_not_determine_witness() {
        let mut seen: Vec<(PresentedPuzzle, Vec<u64>)> = Vec::new();
        for seed in 0..20u64 {
            let g = generate(seed * 131 + 7, 12, 101, 6).unwrap();
            let view = g.presented();
            assert_eq!(view, g.puzzle.presented());
            assert_eq!((view.n, view.q, view.r), (12, 101, 6));
            assert_eq!(view.decoding_radius(), 3);
            if let Some((_, other_witness)) =
                seen.iter().find(|(v, w)| *v == view && *w != g.witness)
            {
                assert_ne!(*other_witness, g.witness);
                // Scorer side is unchanged by the split.
                assert!(g.puzzle.accepts(&g.witness).unwrap());
                assert_eq!(g.puzzle.reconstruct().unwrap(), g.witness);
                return;
            }
            seen.push((view, g.witness.clone()));
        }
        panic!("20 seeds, one presented view, all witnesses equal: view would determine witness");
    }

    #[test]
    fn debug_redacts_scorer_private_fields() {
        let g = generate(42, 12, 101, 6).unwrap();
        assert_eq!(
            format!("{:?}", g.puzzle),
            "Puzzle { n: 12, q: 101, r: 6, a: \"<redacted>\", b: \"<redacted>\", \
             checks: \"<redacted>\" }"
        );
        let dbg = format!("{:?}", g);
        assert!(dbg.contains("seed: \"<redacted>\""), "{dbg}");
        assert!(dbg.contains("witness: \"<redacted>\""), "{dbg}");
        // No witness/check values anywhere in either rendering.
        for v in g.witness.iter().chain(g.puzzle.checks.iter()) {
            assert!(!dbg.contains(&format!("[{v}")), "{dbg}");
        }
    }

    #[test]
    fn json_present_and_withheld_witness_carry_no_private_fields() {
        for input in [
            r#"{"mode":"present","seed":42,"n":12,"q":101,"r":6}"#,
            r#"{"mode":"generate","seed":42,"n":12,"q":101,"r":6,"include_witness":false}"#,
        ] {
            let out = syndrome_witness_from_json(&j(input)).unwrap();
            for key in [
                "\"a\":",
                "\"b\":",
                "\"checks\":",
                "\"puzzle\":",
                "\"witness\":[",
            ] {
                assert!(!out.contains(key), "{input} -> {out} leaks {key}");
            }
            assert!(
                out.contains("\"presented\":{\"n\":12,\"q\":101,\"r\":6"),
                "{out}"
            );
        }
        let out = syndrome_witness_from_json(&j(
            r#"{"mode":"generate","seed":42,"n":12,"q":101,"r":6,"include_witness":false}"#,
        ))
        .unwrap();
        assert!(out.contains("\"seed\":null"), "{out}");
        // Default generate is scorer-private in full and its
        // bytes are pinned elsewhere; it must keep the puzzle.
        let out =
            syndrome_witness_from_json(&j(r#"{"mode":"generate","seed":42,"n":12,"q":101,"r":6}"#))
                .unwrap();
        assert!(
            out.contains("\"puzzle\":{\"n\":12,\"q\":101,\"r\":6,\"a\":[["),
            "{out}"
        );
        assert!(out.contains("\"witness\":["), "{out}");
    }
}
