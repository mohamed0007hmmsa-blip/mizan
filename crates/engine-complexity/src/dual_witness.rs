//! Dual-Certificate Cycle-Regret Witness (DCCRW) and the unified
//! deviation algebra (local development, 2026-12-19).
//!
//! Construction. A witness permutation `pi`, row potentials
//! `u`, column potentials `v`, and a reduced-cost kernel `r`
//! with `r[i][pi(i)] = 0` and `r[i][j] > 0` off the witness are
//! generated together from a seed. The presented cost kernel is
//! `c[i][j] = u[i] + v[j] + r[i][j]`. For any permutation answer
//! `sigma`, `cost(sigma) = sum(u) + sum(v) + regret(sigma)`
//! where `regret(sigma) = sum_i r[i][sigma(i)] >= 0`, with
//! equality iff `sigma = pi`. The witness is therefore the
//! unique optimum, certified by the dual potentials, and the
//! regret decomposes exactly over the cycles of the relative
//! permutation `pi^-1 o sigma`: each nontrivial cycle is one
//! precise error pattern (a swap, a 3-cycle rotation, ...)
//! carrying its own regret charge.
//!
//! This competes with the syndrome candidate: syndrome
//! diagnoses sparse errors in a general vector from compressed
//! checks; DCCRW diagnoses permutation errors (symbol, color,
//! and position swaps -- the failure mode Mizan actually
//! observes) with an exact graded deviation, a stability
//! margin, and controlled tight-cycle punctures.
//!
//! Unified deviation algebra. Every witness-certified family
//! plugs into one algorithm by supplying a witness generated
//! with the question, a certificate forcing one acceptance
//! class, and a deviation that is zero exactly on the ideal
//! class and additive over degrees of freedom. DCCRW regret
//! and syndrome weight are two instances. [`DeviationProfile`]
//! carries deviation, scale, and pattern signature across
//! families; relative score, two-model pattern comparison,
//! one-model logical consistency across tests, and generation
//! guidance (escalate, target the dominant pattern component,
//! change family, confirm on fresh seeds) are the same code
//! for every family.
//!
//! Honest limits. The mathematics is classical assignment
//! duality, reduced costs, complementary slackness, and
//! permutation cycle decomposition; novelty, if any, is the
//! witness-first measurement protocol composition. An explicit
//! cost matrix is solvable in polynomial time by the Hungarian
//! algorithm (implemented here as the shortcut baseline), so
//! difficulty must come from the presentation layer that hides
//! the assignment structure inside symbols, colors, shapes,
//! and interlocking laws. Regret magnitude and margin are not
//! difficulty or capability: scaling the kernel scales regret
//! without changing the task. The deviation algebra does not
//! prove that deviation measures general intelligence; that
//! transfer premise (hH) needs empirical evidence. A test type
//! with no witness, no certificate, or no exact deviation
//! does not enter headline measurement.

/// Largest supported assignment size (quadratic storage).
pub const MAX_N: usize = 512;
/// Largest size for exact brute-force margin / optima counting.
pub const MAX_BRUTE_N: usize = 9;

#[derive(Debug, Clone)]
struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, bound: u64) -> u64 {
        debug_assert!(bound > 0);
        ((self.next_u64() as u128 * bound as u128) >> 64) as u64
    }
    fn range_i64(&mut self, lo: i64, hi_exclusive: i64) -> i64 {
        debug_assert!(hi_exclusive > lo);
        lo + self.below((hi_exclusive - lo) as u64) as i64
    }
}

/// One relative-permutation cycle in an answer's error anatomy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CycleRegret {
    /// Rows in cycle order (relative permutation orbit).
    pub rows: Vec<usize>,
    /// Sum of reduced costs selected on these rows.
    pub regret: i64,
}

/// Score of one permutation answer against the witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DualScore {
    /// 1 iff the answer is exactly the witness, else 0.
    pub verdict: u8,
    /// Exact deviation from the ideal: sum of selected reduced
    /// costs. Zero iff verdict is 1.
    pub regret: i64,
    /// Rows whose selected column differs from the witness.
    pub moved: usize,
    /// Nontrivial relative-permutation cycles with their regret
    /// charges. Cycle regrets sum to total regret.
    pub cycles: Vec<CycleRegret>,
    /// Pattern signature: sorted nontrivial cycle lengths.
    pub pattern: Vec<i64>,
}

/// A generated DCCRW instance: witness, dual certificate, and
/// cost kernel produced together from one seed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DualWitness {
    /// Assignment size.
    pub n: usize,
    /// Witness permutation: row `i` takes column `witness[i]`.
    pub witness: Vec<usize>,
    /// Row potentials.
    pub u: Vec<i64>,
    /// Column potentials.
    pub v: Vec<i64>,
    /// Reduced-cost kernel: zero on witness cells, positive
    /// off witness (unless punctured).
    pub reduced: Vec<Vec<i64>>,
    /// Presented cost kernel `u[i] + v[j] + reduced[i][j]`.
    pub cost: Vec<Vec<i64>>,
}

impl DualWitness {
    /// Generate witness, potentials, and reduced costs together
    /// from `seed`. Off-witness reduced costs lie in
    /// `1..=scale` with a deterministic feature interaction so
    /// the kernel is not a constant matrix.
    pub fn generate(seed: u64, n: usize, scale: i64) -> Result<Self, String> {
        if n == 0 || n > MAX_N {
            return Err(format!("n must be in 1..={MAX_N}, got {n}"));
        }
        if !(1..=1_000_000).contains(&scale) {
            return Err(format!("scale must be in 1..=1000000, got {scale}"));
        }
        let mut rng = Rng(seed ^ 0xDCC9_2026_1219);
        let mut witness: Vec<usize> = (0..n).collect();
        for i in (1..n).rev() {
            let j = rng.below((i + 1) as u64) as usize;
            witness.swap(i, j);
        }
        let u: Vec<i64> = (0..n).map(|_| rng.range_i64(-50, 51)).collect();
        let v: Vec<i64> = (0..n).map(|_| rng.range_i64(-50, 51)).collect();
        let mut reduced = vec![vec![0i64; n]; n];
        for (i, row) in reduced.iter_mut().enumerate() {
            for (j, cell) in row.iter_mut().enumerate() {
                if j != witness[i] {
                    let feature = ((i as i64 + 1) * (j as i64 + 3)) % 7;
                    *cell = 1 + ((rng.below(scale as u64) as i64 + feature).rem_euclid(scale));
                }
            }
        }
        Self::from_parts(witness, u, v, reduced)
    }

    /// Build from explicit parts, checking shapes and overflow.
    pub fn from_parts(
        witness: Vec<usize>,
        u: Vec<i64>,
        v: Vec<i64>,
        reduced: Vec<Vec<i64>>,
    ) -> Result<Self, String> {
        let n = witness.len();
        if n == 0 || n > MAX_N {
            return Err(format!("n must be in 1..={MAX_N}, got {n}"));
        }
        if u.len() != n
            || v.len() != n
            || reduced.len() != n
            || reduced.iter().any(|row| row.len() != n)
        {
            return Err("shape mismatch in dual witness parts".to_string());
        }
        if !is_permutation(&witness, n) {
            return Err("witness is not a permutation".to_string());
        }
        // A negative reduced cost would let a wrong answer earn
        // negative regret, and a nonzero witness cell would make
        // the witness itself pay regret: both forge the
        // certificate. Zero off-witness cells stay allowed:
        // that is the declared puncture mechanism, and
        // `verify_certificate` still reports it as not unique.
        for (i, row) in reduced.iter().enumerate() {
            for (j, &cell) in row.iter().enumerate() {
                if cell < 0 {
                    return Err("reduced costs must be nonnegative".to_string());
                }
                if j == witness[i] && cell != 0 {
                    return Err("witness cells must be tight (reduced cost 0)".to_string());
                }
            }
        }
        let mut cost = vec![vec![0i64; n]; n];
        for i in 0..n {
            for j in 0..n {
                cost[i][j] = u[i]
                    .checked_add(v[j])
                    .and_then(|x| x.checked_add(reduced[i][j]))
                    .ok_or_else(|| "cost overflow".to_string())?;
            }
        }
        Ok(Self {
            n,
            witness,
            u,
            v,
            reduced,
            cost,
        })
    }

    /// Structural validity for instances built by struct
    /// literal (public fields bypass `from_parts`): shapes,
    /// witness permutation, nonnegative reduced costs, tight
    /// witness cells. Zero off-witness cells (punctures) pass.
    pub(crate) fn validate_structure(&self) -> Result<(), String> {
        if self.n == 0 || self.n > MAX_N {
            return Err(format!("n must be in 1..={MAX_N}, got {}", self.n));
        }
        if self.witness.len() != self.n
            || self.u.len() != self.n
            || self.v.len() != self.n
            || self.reduced.len() != self.n
            || self.reduced.iter().any(|row| row.len() != self.n)
            || self.cost.len() != self.n
            || self.cost.iter().any(|row| row.len() != self.n)
        {
            return Err("shape mismatch in dual witness parts".to_string());
        }
        if !is_permutation(&self.witness, self.n) {
            return Err("witness is not a permutation".to_string());
        }
        for i in 0..self.n {
            for j in 0..self.n {
                if self.reduced[i][j] < 0 {
                    return Err("reduced costs must be nonnegative".to_string());
                }
                if j == self.witness[i] && self.reduced[i][j] != 0 {
                    return Err("witness cells must be tight (reduced cost 0)".to_string());
                }
            }
        }
        Ok(())
    }

    /// Verify the dual certificate: witness cells tight,
    /// off-witness reduced costs strictly positive, costs equal
    /// potentials plus reduced costs. This is the uniqueness
    /// proof check; it never searches the answer space.
    pub fn verify_certificate(&self) -> bool {
        if self.validate_structure().is_err() {
            return false;
        }
        for i in 0..self.n {
            for j in 0..self.n {
                if self.cost[i][j] as i128
                    != self.u[i] as i128 + self.v[j] as i128 + self.reduced[i][j] as i128
                {
                    return false;
                }
                if j == self.witness[i] {
                    if self.reduced[i][j] != 0 {
                        return false;
                    }
                } else if self.reduced[i][j] <= 0 {
                    return false;
                }
            }
        }
        true
    }

    /// Witness cost: exactly the potentials sum.
    pub fn witness_cost(&self) -> i64 {
        // i128 accumulation, clamped: a forged instance with
        // extreme potentials saturates instead of overflowing.
        let total: i128 = self.u.iter().map(|&x| x as i128).sum::<i128>()
            + self.v.iter().map(|&x| x as i128).sum::<i128>();
        total.clamp(i64::MIN as i128, i64::MAX as i128) as i64
    }

    /// Score a permutation answer: verdict, exact regret
    /// deviation, moved count, and cycle-level error anatomy.
    /// Non-permutations are rejected loudly.
    pub fn score(&self, answer: &[usize]) -> Result<DualScore, String> {
        self.validate_structure()?;
        if answer.len() != self.n || !is_permutation(answer, self.n) {
            return Err("answer is not a permutation of the columns".to_string());
        }
        let mut inverse = vec![0usize; self.n];
        for (i, &col) in self.witness.iter().enumerate() {
            inverse[col] = i;
        }
        // Relative permutation on rows: i -> witness^-1(answer(i)).
        let tau: Vec<usize> = (0..self.n).map(|i| inverse[answer[i]]).collect();
        let mut seen = vec![false; self.n];
        let mut cycles = Vec::new();
        let mut regret = 0i64;
        let mut moved = 0usize;
        for i in 0..self.n {
            regret = regret
                .checked_add(self.reduced[i][answer[i]])
                .ok_or_else(|| "regret overflow".to_string())?;
            if answer[i] != self.witness[i] {
                moved += 1;
            }
        }
        for start in 0..self.n {
            if seen[start] {
                continue;
            }
            let mut rows = Vec::new();
            let mut cur = start;
            while !seen[cur] {
                seen[cur] = true;
                rows.push(cur);
                cur = tau[cur];
            }
            if rows.len() > 1 {
                let cycle_regret: i64 =
                    rows.iter()
                        .map(|&i| self.reduced[i][answer[i]] as i128)
                        .sum::<i128>()
                        .clamp(i64::MIN as i128, i64::MAX as i128) as i64;
                cycles.push(CycleRegret {
                    rows,
                    regret: cycle_regret,
                });
            }
        }
        let mut pattern: Vec<i64> = cycles.iter().map(|c| c.rows.len() as i64).collect();
        pattern.sort_unstable();
        Ok(DualScore {
            verdict: u8::from(answer == self.witness.as_slice()),
            regret,
            moved,
            cycles,
            pattern,
        })
    }

    /// Cost of a permutation answer under the presented kernel.
    pub fn answer_cost(&self, answer: &[usize]) -> Result<i64, String> {
        self.validate_structure()?;
        if answer.len() != self.n || !is_permutation(answer, self.n) {
            return Err("answer is not a permutation of the columns".to_string());
        }
        let mut total = 0i64;
        for i in 0..self.n {
            total = total
                .checked_add(self.cost[i][answer[i]])
                .ok_or_else(|| "cost overflow".to_string())?;
        }
        Ok(total)
    }

    /// Minimum off-witness reduced cost (the floor `delta`).
    pub fn floor(&self) -> i64 {
        if self.validate_structure().is_err() {
            return 0;
        }
        let mut best = i64::MAX;
        for i in 0..self.n {
            for j in 0..self.n {
                if j != self.witness[i] {
                    best = best.min(self.reduced[i][j]);
                }
            }
        }
        if self.n < 2 {
            0
        } else {
            best
        }
    }

    /// Proven margin lower bound: every wrong permutation pays
    /// at least `2 * floor`, because it moves at least two rows.
    pub fn margin_lower_bound(&self) -> i64 {
        self.floor().saturating_mul(2)
    }

    /// Exact margin (minimum regret over wrong permutations) by
    /// brute force for small `n`; `None` above the cap.
    pub fn margin_exact(&self) -> Option<i64> {
        if self.n > MAX_BRUTE_N || self.n < 2 || self.validate_structure().is_err() {
            return None;
        }
        let mut best = i128::MAX;
        for perm in permutations(self.n) {
            if perm != self.witness {
                let regret: i128 = (0..self.n).map(|i| self.reduced[i][perm[i]] as i128).sum();
                best = best.min(regret);
            }
        }
        Some(best.clamp(i64::MIN as i128, i64::MAX as i128) as i64)
    }

    /// Count optima (zero-regret permutations) by brute force
    /// for small `n`; `None` above the cap.
    pub fn count_optima_bruteforce(&self) -> Option<usize> {
        if self.n > MAX_BRUTE_N || self.validate_structure().is_err() {
            return None;
        }
        Some(
            permutations(self.n)
                .into_iter()
                .filter(|perm| {
                    (0..self.n)
                        .map(|i| self.reduced[i][perm[i]] as i128)
                        .sum::<i128>()
                        == 0
                })
                .count(),
        )
    }

    /// Puncture a whole tight cycle: zero the reduced costs on
    /// the alternative assignment that rotates witness columns
    /// along `rows`, creating a declared second optimum.
    /// Returns the punctured instance and the alternative.
    pub fn puncture_cycle(&self, rows: &[usize]) -> Result<(Self, Vec<usize>), String> {
        self.validate_structure()?;
        if rows.len() < 2 {
            return Err("a puncture cycle needs at least two rows".to_string());
        }
        let mut sorted = rows.to_vec();
        sorted.sort_unstable();
        sorted.dedup();
        if sorted.len() != rows.len() || rows.iter().any(|&i| i >= self.n) {
            return Err("puncture rows must be distinct and in range".to_string());
        }
        let mut alternative = self.witness.clone();
        for k in 0..rows.len() {
            alternative[rows[k]] = self.witness[rows[(k + 1) % rows.len()]];
        }
        let mut reduced = self.reduced.clone();
        for &i in rows {
            reduced[i][alternative[i]] = 0;
        }
        let punctured = Self::from_parts(
            self.witness.clone(),
            self.u.clone(),
            self.v.clone(),
            reduced,
        )?;
        Ok((punctured, alternative))
    }

    /// Perturb every cost entry by at most `epsilon` in absolute
    /// value (deterministic pattern) and report whether the
    /// witness remains the unique optimum by brute force.
    /// Used to break the stability claim empirically.
    pub fn witness_unique_under_noise(&self, epsilon: i64, seed: u64) -> Option<bool> {
        if self.n > MAX_BRUTE_N || epsilon < 0 || self.validate_structure().is_err() {
            return None;
        }
        let mut rng = Rng(seed);
        let mut noisy = self.cost.clone();
        for row in noisy.iter_mut() {
            for cell in row.iter_mut() {
                // range_i64 needs a span that fits i64; cap the
                // draw span and use checked addition so extreme
                // epsilon/costs report None instead of wrapping.
                let span = epsilon.min(i64::MAX / 2);
                let delta = rng.range_i64(-span, span + 1);
                *cell = cell.checked_add(delta)?;
            }
        }
        let witness_cost: i128 = (0..self.n).map(|i| noisy[i][self.witness[i]] as i128).sum();
        let mut unique = true;
        for perm in permutations(self.n) {
            if perm != self.witness {
                let c: i128 = (0..self.n).map(|i| noisy[i][perm[i]] as i128).sum();
                if c <= witness_cost {
                    unique = false;
                    break;
                }
            }
        }
        Some(unique)
    }
}

/// Whether `p` is a permutation of `0..n`.
pub fn is_permutation(p: &[usize], n: usize) -> bool {
    if p.len() != n {
        return false;
    }
    let mut seen = vec![false; n];
    for &x in p {
        if x >= n || seen[x] {
            return false;
        }
        seen[x] = true;
    }
    true
}

/// All permutations of `0..n` (Heap's algorithm). Caller caps n.
pub fn permutations(n: usize) -> Vec<Vec<usize>> {
    fn heap(k: usize, a: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if k <= 1 {
            out.push(a.clone());
            return;
        }
        for i in 0..k {
            heap(k - 1, a, out);
            if k % 2 == 1 {
                a.swap(0, k - 1);
            } else {
                a.swap(i, k - 1);
            }
        }
    }
    let mut a: Vec<usize> = (0..n).collect();
    let mut out = Vec::new();
    heap(n, &mut a, &mut out);
    out
}

/// Exact Hungarian assignment solver: the polynomial shortcut
/// baseline. On an explicit cost matrix it recovers the witness
/// without any general capability, which is why difficulty must
/// live in the presentation layer. Returns row -> column.
pub fn hungarian(cost: &[Vec<i64>]) -> Result<Vec<usize>, String> {
    let n = cost.len();
    if n == 0 || n > MAX_N || cost.iter().any(|row| row.len() != n) {
        return Err(format!(
            "hungarian needs a nonempty square matrix of size <= {MAX_N}"
        ));
    }
    // Standard O(n^3) potentials algorithm, 1-indexed columns.
    // Potentials in i128 so extreme i64 costs cannot overflow.
    let mut u = vec![0i128; n + 1];
    let mut v = vec![0i128; n + 1];
    let mut p = vec![0usize; n + 1]; // column -> row (1-indexed)
    let mut way = vec![0usize; n + 1];
    for i in 1..=n {
        p[0] = i;
        let mut j0 = 0usize;
        let mut minv = vec![i128::MAX; n + 1];
        let mut used = vec![false; n + 1];
        loop {
            used[j0] = true;
            let i0 = p[j0];
            let mut delta = i128::MAX;
            let mut j1 = 0usize;
            for j in 1..=n {
                if used[j] {
                    continue;
                }
                let cur = cost[i0 - 1][j - 1] as i128 - u[i0] - v[j];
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
    let mut answer = vec![0usize; n];
    for j in 1..=n {
        if p[j] > 0 {
            answer[p[j] - 1] = j - 1;
        }
    }
    Ok(answer)
}

/// Greedy row-minimum baseline (cheap shortcut audit).
pub fn greedy_row_min(cost: &[Vec<i64>]) -> Vec<usize> {
    let n = cost.len();
    if cost.iter().any(|row| row.len() != n) {
        // Ragged input is not an assignment problem; empty
        // result instead of a silent partial answer or panic.
        return Vec::new();
    }
    let mut taken = vec![false; n];
    let mut answer = vec![0usize; n];
    for i in 0..n {
        let mut best: Option<usize> = None;
        for j in 0..n {
            if !taken[j] && best.is_none_or(|b| cost[i][j] < cost[i][b]) {
                best = Some(j);
            }
        }
        let j = best.expect("square matrix has a free column");
        taken[j] = true;
        answer[i] = j;
    }
    answer
}

/// Pair-swap local search baseline: repeatedly apply any
/// improving transposition. The Lean pair-swap trap proves
/// this can certify a non-optimum without a dual certificate.
pub fn pair_swap_local(cost: &[Vec<i64>], start: &[usize]) -> Vec<usize> {
    let n = cost.len();
    if cost.iter().any(|row| row.len() != n) || !is_permutation(start, n) {
        // Not an assignment instance: return the start
        // unchanged rather than panic or "improve" a
        // non-permutation into a claimed answer.
        return start.to_vec();
    }
    let mut answer = start.to_vec();
    let total = |a: &[usize]| -> i128 { (0..n).map(|i| cost[i][a[i]] as i128).sum() };
    loop {
        let current = total(&answer);
        let mut improved = false;
        'outer: for i in 0..n {
            for k in (i + 1)..n {
                answer.swap(i, k);
                if total(&answer) < current {
                    improved = true;
                    break 'outer;
                }
                answer.swap(i, k);
            }
        }
        if !improved {
            return answer;
        }
    }
}

/// Multilayer score: sum of layer regrets plus a nonnegative
/// coupling penalty that vanishes at the joint witness. A
/// negative coupling is rejected: it would cancel positive
/// layer regret and forge a false optimum (Lean refutation).
pub fn coupled_score(
    layers: &[DualWitness],
    answers: &[Vec<usize>],
    coupling_penalty: i64,
) -> Result<i64, String> {
    if layers.is_empty() {
        return Err(
            "coupled score needs at least one layer: empty evidence is not zero deviation"
                .to_string(),
        );
    }
    if layers.len() != answers.len() {
        return Err("layers/answers length mismatch".to_string());
    }
    if coupling_penalty < 0 {
        return Err("negative coupling breaks the certificate and is rejected".to_string());
    }
    let mut total = coupling_penalty;
    for (layer, answer) in layers.iter().zip(answers) {
        total = total
            .checked_add(layer.score(answer)?.regret)
            .ok_or_else(|| "coupled regret overflow".to_string())?;
    }
    Ok(total)
}

// ---------------------------------------------------------------------
// Unified deviation algebra: one profile type for every family.
// ---------------------------------------------------------------------

/// Deviation profile of one answer on one test, from any
/// witness-certified family (permutation regret, syndrome
/// weight, grid content deviation, ...). `pattern` is the
/// precise error signature in family components; `scale` is
/// the declared relative-score convention for the family.
#[derive(Debug, Clone, PartialEq)]
pub struct DeviationProfile {
    /// Family name, e.g. "dual-cycle", "syndrome", "mosaic".
    pub family: String,
    /// Exact deviation from the ideal; zero iff ideal class.
    pub deviation: i64,
    /// Positive relative-score scale for this family.
    pub scale: i64,
    /// Precise pattern signature components.
    pub pattern: Vec<i64>,
}

impl DeviationProfile {
    /// Build a profile, rejecting negative deviation or scale.
    pub fn new(
        family: &str,
        deviation: i64,
        scale: i64,
        pattern: Vec<i64>,
    ) -> Result<Self, String> {
        if family.trim().is_empty() {
            return Err("family must be non-empty".to_string());
        }
        if deviation < 0 {
            return Err("deviation must be nonnegative".to_string());
        }
        if scale <= 0 {
            return Err("scale must be positive".to_string());
        }
        if pattern.iter().any(|&x| x < 0) {
            return Err("pattern components must be nonnegative".to_string());
        }
        Ok(Self {
            family: family.to_string(),
            deviation,
            scale,
            pattern,
        })
    }

    /// Relative score in `(0, 1]`: 1 exactly at the ideal,
    /// strictly decreasing in deviation. Interpretation across
    /// tests requires the scale convention and calibration;
    /// the algebra alone does not interpret itself.
    pub fn relative_score(&self) -> f64 {
        if self.scale <= 0 || self.deviation < 0 {
            // Forged profile (public fields): never NaN or a
            // score above 1 from invalid evidence.
            return 0.0;
        }
        self.scale as f64 / (self.scale as f64 + self.deviation as f64)
    }

    /// Same checks as `new`, for profiles built by struct
    /// literal.
    fn validate(&self) -> Result<(), String> {
        if self.family.trim().is_empty() {
            return Err("family must be non-empty".to_string());
        }
        if self.deviation < 0 {
            return Err("deviation must be nonnegative".to_string());
        }
        if self.scale <= 0 {
            return Err("scale must be positive".to_string());
        }
        if self.pattern.iter().any(|&x| x < 0) {
            return Err("pattern components must be nonnegative".to_string());
        }
        Ok(())
    }

    /// Pattern distance to another profile: componentwise
    /// absolute difference over the longer signature, missing
    /// components counting as zero.
    pub fn pattern_distance(&self, other: &Self) -> i64 {
        let len = self.pattern.len().max(other.pattern.len());
        let total: i128 = (0..len)
            .map(|i| {
                let a = self.pattern.get(i).copied().unwrap_or(0) as i128;
                let b = other.pattern.get(i).copied().unwrap_or(0) as i128;
                (a - b).abs()
            })
            .sum();
        total.clamp(0, i64::MAX as i128) as i64
    }
}

/// Two-model comparison on shared tests: outcome agreement,
/// pattern similarity, and mean relative scores. The similarity
/// is over observable deviation patterns, not internal thinking
/// or a proven mechanism.
#[derive(Debug, Clone, PartialEq)]
pub struct ModelComparison {
    /// Fraction of tests with equal deviation.
    pub outcome_agreement: f64,
    /// 1 minus normalized pattern distance, in `[0, 1]`.
    pub pattern_similarity: f64,
    /// Mean relative score of the first model.
    pub mean_relative_a: f64,
    /// Mean relative score of the second model.
    pub mean_relative_b: f64,
    /// Tests compared.
    pub tests: usize,
}

/// Compare two models' deviation profiles on the same tests.
pub fn compare_models(
    a: &[DeviationProfile],
    b: &[DeviationProfile],
) -> Result<ModelComparison, String> {
    if a.len() != b.len() || a.is_empty() {
        return Err("profiles must be nonempty and equal length".to_string());
    }
    for (x, y) in a.iter().zip(b) {
        x.validate()?;
        y.validate()?;
        if x.family != y.family {
            return Err(format!(
                "family mismatch: {} vs {} are not the same tests",
                x.family, y.family
            ));
        }
    }
    let tests = a.len();
    let agree = a
        .iter()
        .zip(b)
        .filter(|(x, y)| x.deviation == y.deviation)
        .count();
    let mut distance = 0i128;
    let mut norm = 0i128;
    for (x, y) in a.iter().zip(b) {
        distance += x.pattern_distance(y) as i128;
        norm += x.pattern.iter().map(|v| (*v as i128).abs()).sum::<i128>()
            + y.pattern.iter().map(|v| (*v as i128).abs()).sum::<i128>();
    }
    let pattern_similarity = if norm == 0 {
        // Zero pattern charge on both sides: similarity 1 only
        // when deviations actually agree (both ideal); empty
        // patterns with different deviations are not evidence
        // of identical behavior.
        if agree == tests {
            1.0
        } else {
            0.0
        }
    } else {
        (1.0 - distance as f64 / norm as f64).clamp(0.0, 1.0)
    };
    Ok(ModelComparison {
        outcome_agreement: agree as f64 / tests as f64,
        pattern_similarity,
        mean_relative_a: a.iter().map(|p| p.relative_score()).sum::<f64>() / tests as f64,
        mean_relative_b: b.iter().map(|p| p.relative_score()).sum::<f64>() / tests as f64,
        tests,
    })
}

/// One model's logical consistency across tests: total
/// deviation (zero iff every test ideal), mean relative score,
/// and pattern stability (mean pairwise pattern distance
/// within the same family; lower is more consistent).
#[derive(Debug, Clone, PartialEq)]
pub struct ConsistencyReport {
    /// Sum of deviations; zero iff all tests ideal.
    pub total_deviation: i64,
    /// Tests at the ideal exactly.
    pub ideal_tests: usize,
    /// Tests measured.
    pub tests: usize,
    /// Mean relative score.
    pub mean_relative: f64,
    /// Mean pairwise pattern distance within families.
    pub mean_pattern_distance: f64,
}

/// Consistency of one model across its deviation profiles.
pub fn consistency(profiles: &[DeviationProfile]) -> Result<ConsistencyReport, String> {
    if profiles.is_empty() {
        return Err("no profiles".to_string());
    }
    for p in profiles {
        p.validate()?;
    }
    let total_deviation: i128 = profiles.iter().map(|p| p.deviation as i128).sum();
    if total_deviation > i64::MAX as i128 {
        return Err("total deviation overflow".to_string());
    }
    let mut distances = Vec::new();
    for i in 0..profiles.len() {
        for j in (i + 1)..profiles.len() {
            if profiles[i].family == profiles[j].family {
                distances.push(profiles[i].pattern_distance(&profiles[j]) as f64);
            }
        }
    }
    Ok(ConsistencyReport {
        total_deviation: total_deviation as i64,
        ideal_tests: profiles.iter().filter(|p| p.deviation == 0).count(),
        tests: profiles.len(),
        mean_relative: profiles.iter().map(|p| p.relative_score()).sum::<f64>()
            / profiles.len() as f64,
        mean_pattern_distance: if distances.is_empty() {
            0.0
        } else {
            distances.iter().sum::<f64>() / distances.len() as f64
        },
    })
}

/// How the same algorithm guides the next generation step from
/// a model's deviation history.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GenerationGuidance {
    /// Zero deviation everywhere: raise margin/difficulty or
    /// the ceiling stays unmeasured (Lean escalation theorem).
    Escalate,
    /// A dominant pattern component repeats: generate targeted
    /// tests on that component, easier and harder, fresh seeds.
    TargetPattern {
        /// Dominant pattern component index.
        component: usize,
        /// Total charge on that component.
        charge: i64,
    },
    /// Deviation present but no dominant pattern: confirm on
    /// fresh seeds before claiming a weakness (locked
    /// confirmation; discovery is biased selection).
    ConfirmFreshSeeds,
}

/// Decide the next generation step from deviation history.
/// This is the feedback edge that makes measurement and
/// generation one algorithm instead of two programs.
pub fn generation_guidance(profiles: &[DeviationProfile]) -> GenerationGuidance {
    if profiles.is_empty() || profiles.iter().any(|p| p.validate().is_err()) {
        // No (valid) evidence: never escalate on an empty
        // history; collect fresh-seed evidence first.
        return GenerationGuidance::ConfirmFreshSeeds;
    }
    if profiles.iter().all(|p| p.deviation == 0) {
        return GenerationGuidance::Escalate;
    }
    let width = profiles.iter().map(|p| p.pattern.len()).max().unwrap_or(0);
    let mut charges = vec![0i128; width];
    for p in profiles {
        for (i, &v) in p.pattern.iter().enumerate() {
            charges[i] += (v as i128).abs();
        }
    }
    let total: i128 = charges.iter().sum();
    if let Some((component, &charge)) = charges.iter().enumerate().max_by_key(|(_, &c)| c) {
        // Dominant: at least half of all pattern charge and
        // present in at least two tests.
        let present = profiles
            .iter()
            .filter(|p| p.pattern.get(component).copied().unwrap_or(0) != 0)
            .count();
        if total > 0 && charge * 2 > total && present >= 2 {
            return GenerationGuidance::TargetPattern {
                component,
                charge: charge.clamp(0, i64::MAX as i128) as i64,
            };
        }
    }
    GenerationGuidance::ConfirmFreshSeeds
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhaustive_uniqueness_regret_identity_cycle_sum() {
        let mut instances = 0usize;
        let mut answers = 0usize;
        for seed in 0..60u64 {
            for n in 2..=7usize {
                let w = DualWitness::generate(seed * 100 + n as u64, n, 9).unwrap();
                assert!(w.verify_certificate());
                assert_eq!(w.count_optima_bruteforce(), Some(1));
                instances += 1;
                for perm in permutations(n) {
                    let s = w.score(&perm).unwrap();
                    answers += 1;
                    assert_eq!(s.verdict, u8::from(perm == w.witness));
                    assert_eq!(s.regret == 0, perm == w.witness);
                    assert_eq!(w.answer_cost(&perm).unwrap(), w.witness_cost() + s.regret);
                    let cycle_sum: i64 = s.cycles.iter().map(|c| c.regret).sum();
                    assert_eq!(cycle_sum, s.regret);
                    let cycle_rows: usize = s.cycles.iter().map(|c| c.rows.len()).sum();
                    assert_eq!(cycle_rows, s.moved);
                    if perm != w.witness {
                        assert!(s.regret >= w.margin_lower_bound());
                        assert!(s.moved >= 2);
                    }
                }
            }
        }
        println!("exhaustive: {instances} instances, {answers} answers");
        assert!(instances >= 300 && answers > 50_000);
    }

    #[test]
    fn margin_exact_at_least_two_delta() {
        for seed in 0..40u64 {
            let w = DualWitness::generate(seed, 6, 5).unwrap();
            assert!(w.margin_exact().unwrap() >= w.margin_lower_bound());
        }
    }

    #[test]
    fn tight_cycle_puncture_creates_second_optimum() {
        let w = DualWitness::generate(42, 6, 9).unwrap();
        let (punctured, alternative) = w.puncture_cycle(&[0, 2, 4]).unwrap();
        assert!(!punctured.verify_certificate());
        assert_eq!(punctured.count_optima_bruteforce(), Some(2));
        assert_eq!(punctured.score(&alternative).unwrap().regret, 0);
        assert_eq!(punctured.score(&w.witness).unwrap().regret, 0);
    }

    #[test]
    fn one_tight_cell_keeps_uniqueness() {
        // Zero exactly one off-witness cell: no alternating
        // cycle exists, so the optimum stays unique.
        let w = DualWitness::generate(7, 5, 9).unwrap();
        let mut reduced = w.reduced.clone();
        let j = (w.witness[0] + 1) % w.n;
        reduced[0][j] = 0;
        let one =
            DualWitness::from_parts(w.witness.clone(), w.u.clone(), w.v.clone(), reduced).unwrap();
        assert_eq!(one.count_optima_bruteforce(), Some(1));
    }

    #[test]
    fn perturbation_inside_margin_preserves_outside_can_break() {
        // Floor at least 3 by construction below: scale kernel.
        let base = DualWitness::generate(11, 6, 9).unwrap();
        let reduced: Vec<Vec<i64>> = base
            .reduced
            .iter()
            .map(|row| row.iter().map(|&x| x * 10).collect())
            .collect();
        let w = DualWitness::from_parts(
            base.witness.clone(),
            base.u.clone(),
            base.v.clone(),
            reduced,
        )
        .unwrap();
        let margin = w.margin_exact().unwrap();
        // epsilon with 2*n*epsilon < margin: stability theorem.
        let eps = (margin - 1) / (2 * w.n as i64);
        if eps >= 1 {
            for seed in 0..30u64 {
                assert_eq!(w.witness_unique_under_noise(eps, seed), Some(true));
            }
        }
        // Huge noise breaks uniqueness at least sometimes.
        let mut broke = 0usize;
        for seed in 0..30u64 {
            if w.witness_unique_under_noise(margin * 4, seed) == Some(false) {
                broke += 1;
            }
        }
        println!("noise break: {broke}/30 at 4x margin");
        assert!(broke > 0);
    }

    #[test]
    fn hungarian_recovers_witness_shortcut() {
        for seed in 0..40u64 {
            for n in [2usize, 5, 8, 12, 20] {
                let w = DualWitness::generate(seed * 31 + n as u64, n, 20).unwrap();
                assert_eq!(hungarian(&w.cost).unwrap(), w.witness);
            }
        }
    }

    #[test]
    fn pair_swap_trap_local_optimum_not_global() {
        // Classical trap: identity cost 3, every transposition
        // cost 4, the 3-cycle cost 0.
        let cost = vec![vec![1, 0, 3], vec![3, 1, 0], vec![0, 3, 1]];
        let local = pair_swap_local(&cost, &[0, 1, 2]);
        assert_eq!(local, vec![0, 1, 2]);
        assert_eq!(hungarian(&cost).unwrap(), vec![1, 2, 0]);
    }

    #[test]
    fn scaling_scales_regret_not_pattern() {
        let w = DualWitness::generate(3, 6, 9).unwrap();
        let mut answer = w.witness.clone();
        answer.swap(0, 1);
        let s1 = w.score(&answer).unwrap();
        let reduced: Vec<Vec<i64>> = w
            .reduced
            .iter()
            .map(|row| row.iter().map(|&x| x * 100).collect())
            .collect();
        let scaled =
            DualWitness::from_parts(w.witness.clone(), w.u.clone(), w.v.clone(), reduced).unwrap();
        let s2 = scaled.score(&answer).unwrap();
        assert_eq!(s2.regret, s1.regret * 100);
        assert_eq!(s2.pattern, s1.pattern);
        assert_eq!(s2.verdict, s1.verdict);
    }

    #[test]
    fn invalid_inputs_rejected_loudly() {
        let w = DualWitness::generate(1, 4, 9).unwrap();
        assert!(w.score(&[0, 0, 1, 2]).is_err());
        assert!(w.score(&[0, 1, 2]).is_err());
        assert!(w.score(&[0, 1, 2, 9]).is_err());
        assert!(DualWitness::generate(1, 0, 9).is_err());
        assert!(DualWitness::generate(1, 4, 0).is_err());
        assert!(coupled_score(
            std::slice::from_ref(&w),
            std::slice::from_ref(&w.witness),
            -1
        )
        .is_err());
    }

    #[test]
    fn coupled_layers_zero_iff_all_ideal() {
        let layers: Vec<DualWitness> = (0..3u64)
            .map(|s| DualWitness::generate(s, 5, 9).unwrap())
            .collect();
        let ideal: Vec<Vec<usize>> = layers.iter().map(|l| l.witness.clone()).collect();
        assert_eq!(coupled_score(&layers, &ideal, 0).unwrap(), 0);
        assert!(coupled_score(&layers, &ideal, 7).unwrap() > 0);
        let mut wrong = ideal.clone();
        wrong[1].swap(0, 1);
        assert!(coupled_score(&layers, &wrong, 0).unwrap() > 0);
    }

    #[test]
    fn deviation_algebra_comparison_consistency_guidance() {
        let a = vec![
            DeviationProfile::new("dual-cycle", 0, 10, vec![0, 0]).unwrap(),
            DeviationProfile::new("dual-cycle", 6, 10, vec![2, 0]).unwrap(),
            DeviationProfile::new("syndrome", 3, 10, vec![3]).unwrap(),
        ];
        let b = vec![
            DeviationProfile::new("dual-cycle", 0, 10, vec![0, 0]).unwrap(),
            DeviationProfile::new("dual-cycle", 6, 10, vec![2, 0]).unwrap(),
            DeviationProfile::new("syndrome", 9, 10, vec![0, 4]).unwrap(),
        ];
        let cmp = compare_models(&a, &b).unwrap();
        assert_eq!(cmp.tests, 3);
        assert!((cmp.outcome_agreement - 2.0 / 3.0).abs() < 1e-9);
        assert!(cmp.mean_relative_a > cmp.mean_relative_b);
        let identical = compare_models(&a, &a).unwrap();
        assert_eq!(identical.pattern_similarity, 1.0);
        assert_eq!(identical.outcome_agreement, 1.0);

        let cons = consistency(&a).unwrap();
        assert_eq!(cons.total_deviation, 9);
        assert_eq!(cons.ideal_tests, 1);
        assert_eq!(cons.tests, 3);

        let perfect = vec![
            DeviationProfile::new("dual-cycle", 0, 10, vec![0]).unwrap(),
            DeviationProfile::new("syndrome", 0, 10, vec![0]).unwrap(),
        ];
        assert_eq!(generation_guidance(&perfect), GenerationGuidance::Escalate);
        assert_eq!(consistency(&perfect).unwrap().total_deviation, 0);

        let patterned = vec![
            DeviationProfile::new("dual-cycle", 8, 10, vec![2, 0]).unwrap(),
            DeviationProfile::new("dual-cycle", 12, 10, vec![3, 0]).unwrap(),
            DeviationProfile::new("dual-cycle", 4, 10, vec![2, 1]).unwrap(),
        ];
        assert!(matches!(
            generation_guidance(&patterned),
            GenerationGuidance::TargetPattern { component: 0, .. }
        ));

        let scattered = vec![
            DeviationProfile::new("dual-cycle", 5, 10, vec![1, 4]).unwrap(),
            DeviationProfile::new("syndrome", 5, 10, vec![4, 1]).unwrap(),
        ];
        assert_eq!(
            generation_guidance(&scattered),
            GenerationGuidance::ConfirmFreshSeeds
        );
        assert!(DeviationProfile::new("x", -1, 10, vec![]).is_err());
        assert!(DeviationProfile::new("x", 0, 0, vec![]).is_err());
    }

    #[test]
    fn relative_score_monotone_and_bounded() {
        let mut prev = f64::INFINITY;
        for d in [0i64, 1, 2, 5, 10, 100, 10_000] {
            let p = DeviationProfile::new("dual-cycle", d, 10, vec![]).unwrap();
            let s = p.relative_score();
            assert!(s > 0.0 && s <= 1.0 && s < prev);
            prev = s;
        }
        assert_eq!(
            DeviationProfile::new("x", 0, 10, vec![])
                .unwrap()
                .relative_score(),
            1.0
        );
    }

    #[test]
    fn greedy_baseline_usually_fails_on_masked_potentials() {
        // Shortcut audit: row-min greedy on the presented matrix
        // with masking potentials should rarely recover witness.
        let mut recovered = 0usize;
        let trials = 200usize;
        for seed in 0..trials as u64 {
            let w = DualWitness::generate(seed, 8, 9).unwrap();
            if greedy_row_min(&w.cost) == w.witness {
                recovered += 1;
            }
        }
        println!("greedy recovered {recovered}/{trials}");
        assert!(recovered < trials / 2);
    }
}

#[cfg(test)]
mod audit_tests {
    use super::*;

    #[test]
    fn audit_forged_reduced_costs_rejected() {
        let w = DualWitness::generate(1, 4, 9).unwrap();
        let mut neg = w.reduced.clone();
        neg[0][(w.witness[0] + 1) % 4] = -100;
        assert!(DualWitness::from_parts(w.witness.clone(), w.u.clone(), w.v.clone(), neg).is_err());
        let mut untight = w.reduced.clone();
        untight[0][w.witness[0]] = 50;
        assert!(
            DualWitness::from_parts(w.witness.clone(), w.u.clone(), w.v.clone(), untight).is_err()
        );
        // Struct-literal forgery: no panic, loud errors / false.
        let bad = DualWitness {
            n: 3,
            witness: vec![0, 1],
            u: vec![0],
            v: vec![0, 0, 0],
            reduced: vec![vec![0]],
            cost: vec![vec![0]],
        };
        assert!(!bad.verify_certificate());
        assert!(bad.score(&[0, 1, 2]).is_err());
        assert_eq!(bad.floor(), 0);
        assert_eq!(bad.margin_exact(), None);
        let big = DualWitness {
            n: 2,
            witness: vec![0, 1],
            u: vec![i64::MAX, i64::MAX],
            v: vec![0, 0],
            reduced: vec![vec![0, i64::MAX], vec![i64::MAX, 0]],
            cost: vec![vec![0, i64::MAX], vec![i64::MAX, 0]],
        };
        assert_eq!(big.witness_cost(), i64::MAX);
        assert_eq!(big.margin_lower_bound(), i64::MAX);
        assert!(w.witness_unique_under_noise(-1, 1).is_none());
    }

    #[test]
    fn audit_empty_and_overflow_deviation_evidence() {
        assert!(coupled_score(&[], &[], 0).is_err());
        assert!(DeviationProfile::new("", 0, 10, vec![]).is_err());
        assert!(DeviationProfile::new("x", 5, 10, vec![-3]).is_err());
        let rel = DeviationProfile::new("x", i64::MAX, i64::MAX, vec![])
            .unwrap()
            .relative_score();
        assert!(rel > 0.0 && rel <= 1.0);
        let pa = DeviationProfile::new("x", 5, 10, vec![i64::MAX]).unwrap();
        let pb = DeviationProfile::new("x", 5, 10, vec![0]).unwrap();
        assert_eq!(pa.pattern_distance(&pb), i64::MAX);
        // Zero pattern charge with different deviations: not 1.0.
        let a = vec![DeviationProfile::new("x", 0, 10, vec![0]).unwrap()];
        let b = vec![DeviationProfile::new("x", 100, 10, vec![0]).unwrap()];
        assert_eq!(compare_models(&a, &b).unwrap().pattern_similarity, 0.0);
        assert_eq!(compare_models(&a, &a).unwrap().pattern_similarity, 1.0);
        let other_family = vec![DeviationProfile::new("y", 0, 10, vec![0]).unwrap()];
        assert!(compare_models(&a, &other_family).is_err());
        let forged = vec![DeviationProfile {
            family: "x".into(),
            deviation: -5,
            scale: 0,
            pattern: vec![],
        }];
        assert!(compare_models(&forged, &forged).is_err());
        assert!(consistency(&forged).is_err());
        assert_eq!(
            generation_guidance(&[]),
            GenerationGuidance::ConfirmFreshSeeds
        );
        let huge = vec![
            DeviationProfile::new("x", i64::MAX, 10, vec![]).unwrap(),
            DeviationProfile::new("x", i64::MAX, 10, vec![]).unwrap(),
        ];
        assert!(consistency(&huge).is_err());
        let huge_pat = vec![
            DeviationProfile::new("x", 5, 10, vec![i64::MAX]).unwrap(),
            DeviationProfile::new("x", 5, 10, vec![i64::MAX]).unwrap(),
        ];
        assert!(matches!(
            generation_guidance(&huge_pat),
            GenerationGuidance::TargetPattern {
                charge: i64::MAX,
                ..
            }
        ));
    }

    #[test]
    fn audit_baselines_on_corrupt_matrices() {
        // Extreme costs: exact i128 potentials, no overflow.
        let ans = hungarian(&[vec![i64::MAX, i64::MIN], vec![i64::MIN, i64::MAX]]).unwrap();
        assert_eq!(ans, vec![1, 0]);
        assert!(hungarian(&vec![vec![0; MAX_N + 1]; MAX_N + 1]).is_err());
        assert_eq!(greedy_row_min(&[vec![1, 2], vec![3]]), Vec::<usize>::new());
        assert_eq!(
            pair_swap_local(&[vec![1, 2], vec![2, 1]], &[0, 0]),
            vec![0, 0]
        );
        assert_eq!(pair_swap_local(&[vec![1, 2], vec![3]], &[0, 1]), vec![0, 1]);
    }
}
