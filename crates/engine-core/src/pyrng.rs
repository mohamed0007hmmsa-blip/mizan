//! Python `random.Random` compatible RNG: MT19937 with
//! `init_by_array` seeding, bit-exact with CPython.
//!
//! The Python engine seeds `random.Random(seed)` with non-negative
//! int seeds everywhere; the same seed must produce the same task in
//! Rust, so this is a faithful port of CPython's seeding and draw
//! methods, not a generic MT19937:
//!
//! * Seed version 2 for ints: the seed is `abs(seed)`, split into
//!   little-endian 32-bit words (seed 0 -> `[0]`), fed to
//!   `init_by_array`.
//! * `random()`: `(a >> 5) * 2^26 + (b >> 6)` over `2^53`, where
//!   `a`, `b` are consecutive `genrand_uint32` outputs.
//! * `getrandbits(k)`: for `k <= 32`, `genrand >> (32 - k)`; for
//!   larger `k`, little-endian 32-bit words with the excess bits of
//!   the most significant word shifted off.
//! * `_randbelow(n)`: `k = n.bit_length()`, draw `getrandbits(k)`
//!   until `< n` (so `_randbelow(1)` still consumes a draw);
//!   `_randbelow(0)` returns 0 without drawing.
//! * `randrange` / `randint` / `choice` / `shuffle` / `sample` /
//!   `uniform` follow CPython's algorithms exactly, including
//!   `sample`'s pool-vs-selected-set switch.
//!
//! Unit tests below carry vectors printed from CPython
//! (`python3`, seeds 0, 1, 42, 1207) and must match exactly.

const N: usize = 624;
const M: usize = 397;
const MATRIX_A: u32 = 0x9908_b0df;
const UPPER_MASK: u32 = 0x8000_0000;
const LOWER_MASK: u32 = 0x7fff_ffff;

/// A `random.Random`-compatible generator (int seeds).
#[derive(Clone, Debug)]
pub struct PyRandom {
    mt: [u32; N],
    index: usize,
}

impl PyRandom {
    /// `random.Random(seed)` for a non-negative int seed (the only
    /// kind the engine uses; Python takes `abs` first, so use
    /// [`PyRandom::seed_i128`] for possibly-negative seeds).
    pub fn new(seed: u64) -> Self {
        Self::seed_words(&words_of_u128(seed as u128))
    }

    /// `random.Random(seed)` for a signed seed: CPython seeds from
    /// `abs(seed)` (version 2), so `Random(-1) == Random(1)`.
    pub fn seed_i128(seed: i128) -> Self {
        Self::seed_words(&words_of_u128(seed.unsigned_abs()))
    }

    /// Seed from an arbitrary-precision non-negative int given as
    /// little-endian 32-bit words (CPython's internal key array).
    /// An empty slice means seed 0, i.e. the key `[0]`.
    /// Non-minimal spellings are normalised first (trailing zero
    /// words stripped): the words denote an integer, and CPython
    /// seeds from the integer, so `[0, 0]` is seed 0, not a
    /// different generator. Minimal spellings are unchanged.
    pub fn seed_words(key: &[u32]) -> Self {
        let mut key = key;
        while key.len() > 1 && key[key.len() - 1] == 0 {
            key = &key[..key.len() - 1];
        }
        let key: &[u32] = if key.is_empty() { &[0] } else { key };
        let mut rng = PyRandom {
            mt: [0; N],
            index: N,
        };
        rng.init_by_array(key);
        rng
    }

    /// CPython `init_genrand`.
    fn init_genrand(&mut self, s: u32) {
        self.mt[0] = s;
        for i in 1..N {
            self.mt[i] = 1812433253u32
                .wrapping_mul(self.mt[i - 1] ^ (self.mt[i - 1] >> 30))
                .wrapping_add(i as u32);
        }
        self.index = N;
    }

    /// CPython `init_by_array` (the MT19937 reference algorithm).
    fn init_by_array(&mut self, key: &[u32]) {
        self.init_genrand(19650218);
        let mut i = 1usize;
        let mut j = 0usize;
        let mut k = N.max(key.len());
        while k > 0 {
            self.mt[i] = (self.mt[i]
                ^ (self.mt[i - 1] ^ (self.mt[i - 1] >> 30)).wrapping_mul(1664525))
            .wrapping_add(key[j])
            .wrapping_add(j as u32);
            i += 1;
            j += 1;
            if i >= N {
                self.mt[0] = self.mt[N - 1];
                i = 1;
            }
            if j >= key.len() {
                j = 0;
            }
            k -= 1;
        }
        let mut k = N - 1;
        while k > 0 {
            self.mt[i] = (self.mt[i]
                ^ (self.mt[i - 1] ^ (self.mt[i - 1] >> 30)).wrapping_mul(1566083941))
            .wrapping_sub(i as u32);
            i += 1;
            if i >= N {
                self.mt[0] = self.mt[N - 1];
                i = 1;
            }
            k -= 1;
        }
        self.mt[0] = 0x8000_0000;
    }

    /// CPython `genrand_uint32`.
    pub fn genrand_uint32(&mut self) -> u32 {
        if self.index >= N {
            self.twist();
        }
        let mut y = self.mt[self.index];
        self.index += 1;
        y ^= y >> 11;
        y ^= (y << 7) & 0x9d2c_5680;
        y ^= (y << 15) & 0xefc6_0000;
        y ^= y >> 18;
        y
    }

    fn twist(&mut self) {
        for i in 0..N {
            let y = (self.mt[i] & UPPER_MASK) | (self.mt[(i + 1) % N] & LOWER_MASK);
            let mut x = self.mt[(i + M) % N] ^ (y >> 1);
            if y & 1 != 0 {
                x ^= MATRIX_A;
            }
            self.mt[i] = x;
        }
        self.index = 0;
    }

    /// Python `getrandbits(k)` for `k <= 128`.
    pub fn getrandbits(&mut self, k: u32) -> u128 {
        assert!(k <= 128, "getrandbits({k}) > 128 not supported");
        if k == 0 {
            return 0;
        }
        if k <= 32 {
            return (self.genrand_uint32() >> (32 - k)) as u128;
        }
        let mut value: u128 = 0;
        let mut remaining = k;
        let mut shift = 0u32;
        while remaining > 0 {
            let mut word = self.genrand_uint32();
            if remaining < 32 {
                word >>= 32 - remaining;
            }
            value |= (word as u128) << shift;
            shift += 32;
            remaining = remaining.saturating_sub(32);
        }
        value
    }

    /// Python `random()`: a float in [0.0, 1.0).
    pub fn random(&mut self) -> f64 {
        let a = self.genrand_uint32() >> 5;
        let b = self.genrand_uint32() >> 6;
        (a as f64 * 67108864.0 + b as f64) * (1.0 / 9007199254740992.0)
    }

    /// Python `_randbelow(n)`: uniform in [0, n). `_randbelow(0)`
    /// is 0 and draws nothing; `_randbelow(1)` is 0 but still
    /// consumes `getrandbits(1)` draws until one is 0.
    pub fn randbelow(&mut self, n: u64) -> u64 {
        self.randbelow_u128(n as u128) as u64
    }

    /// `_randbelow(n)` for `n` up to 2^64 (the full-`i64`-range
    /// `randint` case): CPython draws `getrandbits(k)` with
    /// `k = n.bit_length()` (65 for n = 2^64) until `< n`, and
    /// so does this, keeping the draw sequence bit-exact.
    fn randbelow_u128(&mut self, n: u128) -> u128 {
        if n == 0 {
            return 0;
        }
        let k = 128 - n.leading_zeros();
        loop {
            let r = self.getrandbits(k);
            if r < n {
                return r;
            }
        }
    }

    /// Python `randrange(stop)`: uniform in [0, stop).
    pub fn randrange(&mut self, stop: i64) -> i64 {
        self.randrange_range(0, stop, 1)
    }

    /// Python `randrange(start, stop, step)`. All arithmetic is
    /// `i128`: the full `i64` span (`randrange(i64::MIN,
    /// i64::MAX)`, step `i64::MAX`, negative full span) overflowed
    /// `stop - start` / `width + step` before, panicking in debug
    /// and wrapping in release. Draw sequences for previously
    /// working ranges are unchanged.
    pub fn randrange_range(&mut self, start: i64, stop: i64, step: i64) -> i64 {
        self.randrange_i128(start as i128, stop as i128, step as i128) as i64
    }

    fn randrange_i128(&mut self, start: i128, stop: i128, step: i128) -> i128 {
        assert!(step != 0, "zero step for randrange()");
        let width = stop - start;
        // CPython's n formula. Rust division truncates toward
        // zero where Python floors; the two agree whenever
        // n > 0 (the only case that draws), and both give
        // n <= 0 for empty ranges.
        let n = if step > 0 {
            (width + step - 1) / step
        } else {
            (width + step + 1) / step
        };
        assert!(
            n > 0,
            "empty range for randrange() ({start}, {stop}, {step})"
        );
        start + step * self.randbelow_u128(n as u128) as i128
    }

    /// Python `randint(a, b)`: uniform in [a, b], both inclusive.
    /// `randint(0, i64::MAX)` and the full range
    /// `randint(i64::MIN, i64::MAX)` work (via `i128`, matching
    /// CPython's draws); `b + 1` overflowed before.
    pub fn randint(&mut self, a: i64, b: i64) -> i64 {
        self.randrange_i128(a as i128, b as i128 + 1, 1) as i64
    }

    /// Python `uniform(a, b)`: `a + (b - a) * random()`.
    pub fn uniform(&mut self, a: f64, b: f64) -> f64 {
        a + (b - a) * self.random()
    }

    /// Python `choice(seq)`: index of the chosen element.
    pub fn choice_index(&mut self, len: usize) -> usize {
        assert!(len > 0, "Cannot choose from an empty sequence");
        self.randbelow(len as u64) as usize
    }

    /// Python `choice(seq)`.
    pub fn choice<'a, T>(&mut self, seq: &'a [T]) -> &'a T {
        &seq[self.choice_index(seq.len())]
    }

    /// Python `shuffle(x)` in place (Fisher-Yates from the end).
    pub fn shuffle<T>(&mut self, x: &mut [T]) {
        for i in (1..x.len()).rev() {
            let j = self.randbelow((i + 1) as u64) as usize;
            x.swap(i, j);
        }
    }

    /// Python `sample(range(n), k)`: the chosen indices, in
    /// CPython's exact order (pool method for small n, selected-set
    /// method for large n). Panics on `k > n` or an
    /// unmaterialisable size; use [`PyRandom::try_sample_indices`]
    /// for untrusted `n`/`k`.
    pub fn sample_indices(&mut self, n: usize, k: usize) -> Vec<usize> {
        self.try_sample_indices(n, k)
            .unwrap_or_else(|e| panic!("{e}"))
    }

    /// Checked [`PyRandom::sample_indices`]: `k > n` and
    /// population/sample sizes too large to materialise are
    /// clean `Err`s (same messages), decided by `try_reserve`
    /// before allocating -- never an allocator abort or panic.
    /// Draw sequence on success is identical.
    pub fn try_sample_indices(&mut self, n: usize, k: usize) -> Result<Vec<usize>, String> {
        if k > n {
            return Err("Sample larger than population or is negative".to_string());
        }
        let mut setsize = 21usize;
        if k > 5 {
            // setsize += 4 ** ceil(log(k * 3, 4)); saturating so
            // an absurd k cannot overflow before the allocation
            // guard below refuses it cleanly.
            let mut pow = 1usize;
            while pow < k.saturating_mul(3) {
                match pow.checked_mul(4) {
                    Some(next) => pow = next,
                    None => break,
                }
            }
            setsize = setsize.saturating_add(pow);
        }
        if n <= setsize {
            // try_reserve: an unallocatable population is a clean
            // Err with a message, not an allocator abort.
            let mut pool: Vec<usize> = Vec::new();
            pool.try_reserve_exact(n)
                .map_err(|_| format!("sample population {n} too large to materialise"))?;
            pool.extend(0..n);
            let mut result = Vec::new();
            result
                .try_reserve_exact(k)
                .map_err(|_| format!("sample size {k} too large to materialise"))?;
            for _ in 0..k {
                let j = self.randbelow(pool.len() as u64) as usize;
                result.push(pool[j]);
                pool[j] = pool[pool.len() - 1];
                pool.pop();
            }
            Ok(result)
        } else {
            let mut selected: Vec<usize> = Vec::new();
            selected
                .try_reserve_exact(k)
                .map_err(|_| format!("sample size {k} too large to materialise"))?;
            // Membership only (never iterated), so hash order
            // cannot leak into the result: the draw sequence and
            // result order are exactly CPython's, as with the
            // linear scan this replaces. The scan was O(k^2)
            // (k=30000 from n=1e9 took ~6.5s in a debug build);
            // CPython's selected set is O(k), and so is this.
            let mut seen: std::collections::HashSet<usize> = std::collections::HashSet::new();
            seen.try_reserve(k)
                .map_err(|_| format!("sample size {k} too large to materialise"))?;
            for _ in 0..k {
                let mut j = self.randbelow(n as u64) as usize;
                while !seen.insert(j) {
                    j = self.randbelow(n as u64) as usize;
                }
                selected.push(j);
            }
            Ok(selected)
        }
    }

    /// Python `sample(population, k)`.
    pub fn sample<T: Clone>(&mut self, population: &[T], k: usize) -> Vec<T> {
        self.sample_indices(population.len(), k)
            .into_iter()
            .map(|i| population[i].clone())
            .collect()
    }

    /// Checked [`PyRandom::sample`].
    pub fn try_sample<T: Clone>(&mut self, population: &[T], k: usize) -> Result<Vec<T>, String> {
        Ok(self
            .try_sample_indices(population.len(), k)?
            .into_iter()
            .map(|i| population[i].clone())
            .collect())
    }
}

/// Little-endian 32-bit words of a non-negative int; 0 -> `[0]`
/// (CPython seed version 2).
fn words_of_u128(mut v: u128) -> Vec<u32> {
    if v == 0 {
        return vec![0];
    }
    let mut words = Vec::new();
    while v > 0 {
        words.push((v & 0xffff_ffff) as u32);
        v >>= 32;
    }
    words
}

#[cfg(test)]
mod tests {
    use super::*;

    // Vectors printed from CPython (python3) on 2026-12-18:
    //   r = random.Random(seed); [r.random() for _ in range(10)] etc.
    #[test]
    fn random_vectors() {
        let cases: [(u64, [f64; 10]); 4] = [
            (
                0,
                [
                    0.8444218515250481,
                    0.7579544029403025,
                    0.420571580830845,
                    0.25891675029296335,
                    0.5112747213686085,
                    0.4049341374504143,
                    0.7837985890347726,
                    0.30331272607892745,
                    0.4765969541523558,
                    0.5833820394550312,
                ],
            ),
            (
                1,
                [
                    0.13436424411240122,
                    0.8474337369372327,
                    0.763774618976614,
                    0.2550690257394217,
                    0.49543508709194095,
                    0.4494910647887381,
                    0.651592972722763,
                    0.7887233511355132,
                    0.0938595867742349,
                    0.02834747652200631,
                ],
            ),
            (
                42,
                [
                    0.6394267984578837,
                    0.025010755222666936,
                    0.27502931836911926,
                    0.22321073814882275,
                    0.7364712141640124,
                    0.6766994874229113,
                    0.8921795677048454,
                    0.08693883262941615,
                    0.4219218196852704,
                    0.029797219438070344,
                ],
            ),
            (
                1207,
                [
                    0.7130961390339504,
                    0.02842431561195713,
                    0.8250477559226882,
                    0.8612463640719464,
                    0.09259598475325936,
                    0.5692147875580228,
                    0.4169662311192883,
                    0.5801738947618046,
                    0.23729486811968148,
                    0.8267781405236343,
                ],
            ),
        ];
        for (seed, expected) in cases {
            let mut rng = PyRandom::new(seed);
            for want in expected {
                assert_eq!(rng.random(), want, "seed {seed}");
            }
        }
    }

    #[test]
    fn randrange_choice_shuffle_vectors() {
        let randrange100: [(u64, [i64; 10]); 4] = [
            (0, [49, 97, 53, 5, 33, 65, 62, 51, 38, 61]),
            (1, [17, 72, 97, 8, 32, 15, 63, 97, 57, 60]),
            (42, [81, 14, 3, 94, 35, 31, 28, 17, 94, 13]),
            (1207, [91, 80, 3, 7, 37, 29, 11, 89, 72, 67]),
        ];
        for (seed, expected) in randrange100 {
            let mut rng = PyRandom::new(seed);
            let got: Vec<i64> = (0..10).map(|_| rng.randrange(100)).collect();
            assert_eq!(got, expected, "randrange seed {seed}");
        }
        let choices: [(u64, &str); 4] = [
            (0, "ggaehgehfd"),
            (1, "cbebhhhgdb"),
            (42, "baeddcbbga"),
            (1207, "aaedbgddbc"),
        ];
        for (seed, expected) in choices {
            let mut rng = PyRandom::new(seed);
            let seq: Vec<char> = "abcdefgh".chars().collect();
            let got: String = (0..10).map(|_| *rng.choice(&seq)).collect();
            assert_eq!(got, expected, "choice seed {seed}");
        }
        let shuffles: [(u64, [i32; 10]); 4] = [
            (0, [7, 8, 1, 5, 3, 4, 2, 0, 9, 6]),
            (1, [6, 8, 9, 7, 5, 3, 0, 4, 1, 2]),
            (42, [7, 3, 2, 8, 5, 6, 9, 4, 0, 1]),
            (1207, [5, 2, 7, 3, 8, 1, 6, 4, 9, 0]),
        ];
        for (seed, expected) in shuffles {
            let mut rng = PyRandom::new(seed);
            let mut x: Vec<i32> = (0..10).collect();
            rng.shuffle(&mut x);
            assert_eq!(x, expected, "shuffle seed {seed}");
        }
    }

    #[test]
    fn getrandbits_randint_sample_uniform_vectors() {
        let bits: [(u64, [u32; 3]); 4] = [
            (0, [3626764237, 1654615998, 3255389356]),
            (1, [577090037, 2444712010, 3639700191]),
            (42, [2746317213, 478163327, 107420369]),
            (1207, [3062724576, 2691694432, 122081521]),
        ];
        for (seed, expected) in bits {
            let mut rng = PyRandom::new(seed);
            for want in expected {
                assert_eq!(rng.getrandbits(32), want as u128, "seed {seed}");
            }
        }
        // randint(1, 6), sample(range(20), 5), uniform(0, 1)
        let mut rng = PyRandom::new(42);
        let got: Vec<i64> = (0..10).map(|_| rng.randint(1, 6)).collect();
        assert_eq!(got, [6, 1, 1, 6, 3, 2, 2, 2, 6, 1]);
        assert_eq!(PyRandom::new(42).sample_indices(20, 5), [3, 0, 8, 7, 16]);
        assert_eq!(PyRandom::new(0).sample_indices(20, 5), [12, 13, 1, 8, 15]);
        // Large-n sample takes the selected-set branch in CPython.
        assert_eq!(
            PyRandom::new(42).sample_indices(100, 5),
            [81, 14, 3, 94, 35]
        );
        assert_eq!(PyRandom::new(42).sample_indices(10, 5), [1, 0, 4, 9, 6]);
        assert_eq!(PyRandom::new(42).uniform(0.0, 1.0), 0.6394267984578837);
        // getrandbits edge cases (CPython seed 42).
        let mut rng = PyRandom::new(42);
        assert_eq!(rng.getrandbits(0), 0);
        assert_eq!(rng.getrandbits(1), 1);
        assert_eq!(rng.getrandbits(33), 478163327);
        assert_eq!(rng.getrandbits(64), 5073395517033431291);
        // randrange with step (CPython seed 7).
        let mut rng = PyRandom::new(7);
        let got: Vec<i64> = (0..5).map(|_| rng.randrange_range(0, 100, 7)).collect();
        assert_eq!(got, [35, 14, 42, 70, 0]);
    }

    #[test]
    fn extreme_ranges_match_cpython() {
        // Vectors printed from CPython random.Random(1) on
        // 2026-12-20. Every one of these overflowed (panic in
        // debug, wrap in release) before the i128 rewrite.
        let mut r = PyRandom::new(1);
        let got: Vec<i64> = (0..3).map(|_| r.randint(0, i64::MAX)).collect();
        assert_eq!(
            got,
            [
                1164115433906158532,
                2175216119781798972,
                8711387064946514083
            ]
        );
        let mut r = PyRandom::new(1);
        let got: Vec<i64> = (0..3).map(|_| r.randint(i64::MIN, i64::MAX)).collect();
        assert_eq!(
            got,
            [
                4865782901354085936,
                -7048155917072976836,
                -931725450029404348
            ]
        );
        let mut r = PyRandom::new(1);
        let got: Vec<i64> = (0..3)
            .map(|_| r.randrange_range(i64::MIN, i64::MAX, 1))
            .collect();
        assert_eq!(
            got,
            [
                1276586094810739189,
                5575806193180437215,
                -8059256602948617276
            ]
        );
        let mut r = PyRandom::new(1);
        let got: Vec<i64> = (0..3)
            .map(|_| r.randrange_range(i64::MAX, i64::MIN, -1))
            .collect();
        assert_eq!(
            got,
            [
                -1276586094810739190,
                -5575806193180437216,
                8059256602948617275
            ]
        );
        let mut r = PyRandom::new(1);
        assert_eq!(r.randrange_range(0, i64::MAX, i64::MAX), 0);
        // Absurd sample: clean panic, no overflow/abort.
        let r =
            std::panic::catch_unwind(|| PyRandom::new(1).sample_indices(usize::MAX, usize::MAX));
        assert!(r.is_err());
        // Checked twin: same draws, absurd sizes = Err.
        assert_eq!(
            PyRandom::new(42).try_sample_indices(20, 5),
            Ok(vec![3, 0, 8, 7, 16])
        );
        assert_eq!(
            PyRandom::new(1).try_sample_indices(3, 4),
            Err("Sample larger than population or is negative".to_string())
        );
        assert!(PyRandom::new(1)
            .try_sample_indices(usize::MAX, usize::MAX)
            .is_err());
        assert!(PyRandom::new(1).try_sample(&[10, 20, 30], 4).is_err());
        assert_eq!(PyRandom::new(1).sample_indices(usize::MAX, 1).len(), 1);
    }

    #[test]
    fn seed_semantics() {
        // abs(seed): Random(-1) == Random(1) in CPython.
        assert_eq!(PyRandom::seed_i128(-1).random(), 0.13436424411240122);
        // Big int seed 2**70 + 5 via words (CPython: 0.46679953776226335).
        let mut rng = PyRandom::seed_words(&[5, 0, 64]);
        assert_eq!(rng.random(), 0.46679953776226335);
        // _randbelow(1) consumes draws; _randbelow(0) does not.
        let mut a = PyRandom::new(42);
        assert_eq!(a.randbelow(0), 0);
        assert_eq!(a.random(), PyRandom::new(42).random());
    }

    #[test]
    fn seed_words_normalised_and_large_sample() {
        // Non-minimal word spellings denote the same integer seed.
        assert_eq!(
            PyRandom::seed_words(&[0, 0]).random(),
            PyRandom::new(0).random()
        );
        assert_eq!(
            PyRandom::seed_words(&[5, 0, 64, 0, 0]).random(),
            PyRandom::seed_words(&[5, 0, 64]).random()
        );
        // Selected-set sample branch: exact draws unchanged by
        // the membership-set implementation (values captured
        // before it, seed 1, n=1e9).
        assert_eq!(
            PyRandom::new(1).sample_indices(1_000_000_000, 5),
            [144272509, 611178002, 909925047, 861425548, 820096753]
        );
        let sample = PyRandom::new(1).sample_indices(1_000_000_000, 30_000);
        let mut sorted = sample.clone();
        sorted.sort();
        sorted.dedup();
        assert_eq!(sorted.len(), 30_000);
    }
}
