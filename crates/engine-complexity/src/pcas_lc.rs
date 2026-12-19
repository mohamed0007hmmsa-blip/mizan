//! PCAS-LC: locked-hypothesis confirmation layer
//! (local development, 2026-12-19).
//!
//! The failure this prevents: a pattern is noticed on discovery
//! data, then "confirmed" on the same data, or the hypothesis
//! is quietly edited after seeing confirmation results until it
//! passes. The protocol here makes both mechanically
//! rejectable:
//!
//! 1. **Lock.** [`lock_hypothesis`] takes a pattern descriptor,
//!    a predeclared threshold, a confirmation budget, and the
//!    discovery seeds already used, and returns a commitment
//!    fingerprint over a canonical encoding of all four.
//! 2. **Disjoint seeds.** Discovery seeds live in
//!    `[0, 2^32)`; confirmation seeds live in `[2^32, 2^33)`.
//!    The ranges are disjoint by construction, so no
//!    confirmation seed can equal a discovery seed. The
//!    confirmation seed for counter `c` is derived
//!    deterministically from the commitment:
//!    `2^32 + ((fingerprint_low32 + c) mod 2^32)`, distinct
//!    for distinct counters within any budget up to `2^32`
//!    (the budget cap here is far below that).
//! 3. **Confirm.** [`confirm`] re-fingerprints the presented
//!    hypothesis and rejects on mismatch (any post-lock
//!    mutation of descriptor, threshold, direction, budget, or
//!    discovery-seed set), rejects any trial seed in the
//!    discovery range or in the locked discovery set, rejects
//!    missing/extra/duplicate/wrong confirmation seeds (no
//!    optional stopping, no cherry-picking: exactly the locked
//!    budget, exactly the derived seeds), and only then
//!    evaluates the predeclared threshold.
//!
//! Kill criteria (exact, no post-hoc margin): with direction
//! [`Direction::AtLeast`], the hypothesis is **confirmed** iff
//! `successes / budget >= threshold` and **killed** iff
//! strictly below; [`Direction::AtMost`] mirrors this
//! (confirmed iff `<=`, killed iff strictly above). Equality
//! confirms: the threshold is inclusive, declared at lock time.
//! Comparison is exact integer arithmetic in basis points
//! (`successes * 10_000` vs `threshold_bp * budget`), never
//! floating point. Protocol violations (tampering, seed reuse,
//! wrong trial count) are rejections ([`ConfirmError`]), not
//! kills: a broken protocol says nothing about the hypothesis.
//!
//! Honest limits. The fingerprint is a deterministic in-module
//! hash (FNV-1a over the canonical encoding with a SplitMix64
//! avalanche finalizer), not a cryptographic commitment: it
//! detects mutation inside this protocol, but an adversary who
//! can search for hash collisions, or who simply re-locks a
//! different hypothesis and presents that lock as the original,
//! is outside what this layer can stop. That needs an external
//! timestamped record of the fingerprint at lock time. The
//! threshold rule is also deliberately non-statistical: it
//! evaluates the predeclared rate exactly and claims no
//! significance level; choosing a budget/threshold pair with
//! adequate power is the experimenter's declared choice, locked
//! before confirmation data exists.

/// Discovery seeds must be `< DISCOVERY_SEED_LIMIT`.
pub const DISCOVERY_SEED_LIMIT: u64 = 1 << 32;
/// Confirmation seeds are `>= CONFIRMATION_SEED_BASE`.
pub const CONFIRMATION_SEED_BASE: u64 = 1 << 32;
/// Confirmation seeds are `< CONFIRMATION_SEED_LIMIT`, i.e. in
/// `[2^32, 2^33)`, disjoint from the discovery range.
pub const CONFIRMATION_SEED_LIMIT: u64 = 1 << 33;
/// Thresholds are rates in basis points: 10_000 bp = 100%.
pub const THRESHOLD_SCALE_BP: u32 = 10_000;
/// Smallest lockable confirmation budget. A budget of 1 is
/// lockable but carries no statistical power; the layer
/// enforces the declared budget exactly, it does not choose it.
pub const MIN_CONFIRMATION_BUDGET: u64 = 1;
/// Largest lockable confirmation budget (far below `2^32`, so
/// derived confirmation seeds are provably distinct).
pub const MAX_CONFIRMATION_BUDGET: u64 = 1_000_000;
/// Largest discovery-seed set recorded in a lock.
pub const MAX_DISCOVERY_SEEDS: usize = 1_000_000;

/// Direction of the predeclared threshold.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Direction {
    /// Pattern rate must be at least the threshold.
    AtLeast,
    /// Pattern rate must be at most the threshold.
    AtMost,
}

/// A hypothesis as declared before confirmation: what pattern,
/// what rate confirms it, how many confirmation trials, and
/// which discovery seeds were already spent noticing it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hypothesis {
    /// Pattern descriptor, fingerprinted byte-for-byte
    /// (whitespace changes are mutations). Must be non-empty
    /// after trimming.
    pub pattern_descriptor: String,
    /// Predeclared rate threshold in basis points,
    /// `0..=10_000`.
    pub threshold_bp: u32,
    /// Threshold direction.
    pub direction: Direction,
    /// Exact number of confirmation trials. Confirmation with
    /// fewer or more trials is rejected, never evaluated.
    pub budget: u64,
    /// Discovery seeds already used. Each must be
    /// `< 2^32`; duplicates are rejected at lock time. The
    /// fingerprint covers this set (order-insensitive).
    pub discovery_seeds: Vec<u64>,
}

/// A locked hypothesis: the declaration plus its commitment
/// fingerprint. Construct only via [`lock_hypothesis`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockedHypothesis {
    hypothesis: Hypothesis,
    fingerprint: u64,
}

/// One confirmation trial: the seed it ran on and whether the
/// pattern was present.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Trial {
    /// Seed the trial ran on; must be one of the derived
    /// confirmation seeds.
    pub seed: u64,
    /// Whether the locked pattern was present in this trial.
    pub pattern_present: bool,
}

/// Confirmation verdict. Protocol violations are
/// [`ConfirmError`]s, not verdicts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    /// Observed rate met the predeclared inclusive threshold.
    Confirmed,
    /// Observed rate missed the predeclared threshold.
    Killed,
}

/// Result of a protocol-valid [`confirm`] evaluation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConfirmationOutcome {
    /// Confirmed or killed.
    pub verdict: Verdict,
    /// Trials in which the pattern was present.
    pub successes: u64,
    /// Trials evaluated: always exactly the locked budget.
    pub trials: u64,
    /// Observed rate in basis points, floored
    /// (`successes * 10_000 / budget`). The verdict itself is
    /// computed on the exact fraction, not this floor.
    pub observed_rate_bp: u32,
    /// The predeclared threshold that was evaluated.
    pub threshold_bp: u32,
    /// Commitment fingerprint of the locked hypothesis.
    pub fingerprint: u64,
}

/// Why a lock or confirmation was rejected. A rejection is a
/// protocol failure, not evidence about the hypothesis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConfirmError {
    /// Pattern descriptor empty after trimming.
    EmptyPatternDescriptor,
    /// Threshold above 10_000 bp.
    ThresholdOutOfRange {
        /// The offending threshold.
        threshold_bp: u32,
    },
    /// Budget outside `MIN..=MAX_CONFIRMATION_BUDGET`.
    BudgetOutOfRange {
        /// The offending budget.
        budget: u64,
    },
    /// A discovery seed at or above `2^32` (it would enter the
    /// confirmation range and break disjointness).
    DiscoverySeedOutOfRange {
        /// The offending seed.
        seed: u64,
    },
    /// Duplicate discovery seed in the declaration.
    DuplicateDiscoverySeed {
        /// The duplicated seed.
        seed: u64,
    },
    /// Discovery-seed set larger than the cap.
    TooManyDiscoverySeeds {
        /// Size of the set.
        count: usize,
    },
    /// Presented hypothesis does not match the lock: it was
    /// mutated after locking (or this is a different lock).
    FingerprintMismatch {
        /// Fingerprint recorded at lock time.
        locked: u64,
        /// Fingerprint of the presented hypothesis.
        presented: u64,
    },
    /// A trial ran on a discovery-range seed, or on a seed in
    /// the locked discovery set: confirmation data reuse.
    DiscoverySeedReuse {
        /// The reused seed.
        seed: u64,
    },
    /// Trial count differs from the locked budget (optional
    /// stopping / incomplete confirmation).
    BudgetViolation {
        /// Locked budget.
        expected: u64,
        /// Trials presented.
        presented: u64,
    },
    /// A trial seed is in the confirmation range but is not
    /// one of the derived seeds for this commitment.
    UnexpectedConfirmationSeed {
        /// The unexpected seed.
        seed: u64,
    },
    /// The same confirmation seed presented twice.
    DuplicateTrialSeed {
        /// The duplicated seed.
        seed: u64,
    },
}

impl std::fmt::Display for ConfirmError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ConfirmError::EmptyPatternDescriptor => {
                write!(f, "pattern descriptor must be non-empty")
            }
            ConfirmError::ThresholdOutOfRange { threshold_bp } => write!(
                f,
                "threshold {threshold_bp} bp exceeds {THRESHOLD_SCALE_BP} bp"
            ),
            ConfirmError::BudgetOutOfRange { budget } => write!(
                f,
                "budget {budget} outside {MIN_CONFIRMATION_BUDGET}..={MAX_CONFIRMATION_BUDGET}"
            ),
            ConfirmError::DiscoverySeedOutOfRange { seed } => write!(
                f,
                "discovery seed {seed} is not below 2^32; it would enter the confirmation range"
            ),
            ConfirmError::DuplicateDiscoverySeed { seed } => {
                write!(f, "duplicate discovery seed {seed}")
            }
            ConfirmError::TooManyDiscoverySeeds { count } => {
                write!(f, "{count} discovery seeds exceeds cap {MAX_DISCOVERY_SEEDS}")
            }
            ConfirmError::FingerprintMismatch { locked, presented } => write!(
                f,
                "hypothesis mutated after lock: locked fingerprint {locked:016x}, presented {presented:016x}"
            ),
            ConfirmError::DiscoverySeedReuse { seed } => write!(
                f,
                "confirmation trial reused discovery seed {seed}; confirmation must run on fresh derived seeds"
            ),
            ConfirmError::BudgetViolation {
                expected,
                presented,
            } => write!(
                f,
                "confirmation presented {presented} trials, locked budget is exactly {expected}"
            ),
            ConfirmError::UnexpectedConfirmationSeed { seed } => write!(
                f,
                "trial seed {seed} is not a derived confirmation seed for this commitment"
            ),
            ConfirmError::DuplicateTrialSeed { seed } => {
                write!(f, "confirmation seed {seed} presented more than once")
            }
        }
    }
}
impl std::error::Error for ConfirmError {}

fn validate(h: &Hypothesis) -> Result<(), ConfirmError> {
    if h.pattern_descriptor.trim().is_empty() {
        return Err(ConfirmError::EmptyPatternDescriptor);
    }
    if h.threshold_bp > THRESHOLD_SCALE_BP {
        return Err(ConfirmError::ThresholdOutOfRange {
            threshold_bp: h.threshold_bp,
        });
    }
    if !(MIN_CONFIRMATION_BUDGET..=MAX_CONFIRMATION_BUDGET).contains(&h.budget) {
        return Err(ConfirmError::BudgetOutOfRange { budget: h.budget });
    }
    if h.discovery_seeds.len() > MAX_DISCOVERY_SEEDS {
        return Err(ConfirmError::TooManyDiscoverySeeds {
            count: h.discovery_seeds.len(),
        });
    }
    let mut sorted = h.discovery_seeds.clone();
    sorted.sort_unstable();
    for pair in sorted.windows(2) {
        if pair[0] == pair[1] {
            return Err(ConfirmError::DuplicateDiscoverySeed { seed: pair[0] });
        }
    }
    if let Some(&seed) = sorted.iter().find(|&&s| s >= DISCOVERY_SEED_LIMIT) {
        return Err(ConfirmError::DiscoverySeedOutOfRange { seed });
    }
    Ok(())
}

/// Canonical encoding + deterministic hash. Length-prefixed
/// fields, discovery seeds sorted, so two declarations
/// fingerprint equal iff they declare the same pattern bytes,
/// threshold, direction, budget, and discovery-seed set.
fn fingerprint_of(h: &Hypothesis) -> u64 {
    let mut bytes: Vec<u8> = Vec::new();
    bytes.extend_from_slice(b"PCAS-LC-v1");
    bytes.extend_from_slice(&(h.pattern_descriptor.len() as u64).to_le_bytes());
    bytes.extend_from_slice(h.pattern_descriptor.as_bytes());
    bytes.extend_from_slice(&h.threshold_bp.to_le_bytes());
    bytes.push(match h.direction {
        Direction::AtLeast => 0,
        Direction::AtMost => 1,
    });
    bytes.extend_from_slice(&h.budget.to_le_bytes());
    let mut seeds = h.discovery_seeds.clone();
    seeds.sort_unstable();
    seeds.dedup();
    bytes.extend_from_slice(&(seeds.len() as u64).to_le_bytes());
    for s in seeds {
        bytes.extend_from_slice(&s.to_le_bytes());
    }
    // FNV-1a 64, then SplitMix64 avalanche finalizer.
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for b in bytes {
        hash ^= b as u64;
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    let mut z = hash.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Lock a hypothesis: validate the declaration and return it
/// with its commitment fingerprint. Record the fingerprint
/// externally (timestamped) at this moment; the layer detects
/// later mutation against the lock you present, it cannot
/// prove which lock came first.
pub fn lock_hypothesis(hypothesis: Hypothesis) -> Result<LockedHypothesis, ConfirmError> {
    validate(&hypothesis)?;
    let fingerprint = fingerprint_of(&hypothesis);
    Ok(LockedHypothesis {
        hypothesis,
        fingerprint,
    })
}

impl LockedHypothesis {
    /// Commitment fingerprint recorded at lock time.
    pub fn fingerprint(&self) -> u64 {
        self.fingerprint
    }
    /// Fingerprint as 16 hex digits, for external records.
    pub fn fingerprint_hex(&self) -> String {
        format!("{:016x}", self.fingerprint)
    }
    /// The locked declaration.
    pub fn hypothesis(&self) -> &Hypothesis {
        &self.hypothesis
    }
    /// Confirmation seed for `counter`:
    /// `2^32 + ((fingerprint_low32 + counter) mod 2^32)`, in
    /// `[2^32, 2^33)`, hence disjoint from every discovery
    /// seed (`< 2^32`), and distinct across counters within
    /// the budget. Defined for any counter; confirmation
    /// accepts exactly counters `0..budget`.
    pub fn confirmation_seed(&self, counter: u64) -> u64 {
        CONFIRMATION_SEED_BASE + (self.fingerprint as u32).wrapping_add(counter as u32) as u64
    }
    /// All derived confirmation seeds, counters `0..budget`.
    pub fn confirmation_seeds(&self) -> Vec<u64> {
        (0..self.hypothesis.budget)
            .map(|c| self.confirmation_seed(c))
            .collect()
    }
    /// Method form of [`confirm`].
    pub fn confirm(
        &self,
        presented: &Hypothesis,
        trials: &[Trial],
    ) -> Result<ConfirmationOutcome, ConfirmError> {
        confirm(self, presented, trials)
    }
}

/// Evaluate a locked hypothesis on confirmation trials.
///
/// Order of checks is part of the protocol: fingerprint first
/// (tamper rejection), then discovery-seed reuse, then exact
/// budget, then exact derived-seed set; the threshold is
/// evaluated only for a protocol-valid confirmation. Trials
/// may be presented in any order, but the seed set must be
/// exactly the derived set, each once.
pub fn confirm(
    locked: &LockedHypothesis,
    presented: &Hypothesis,
    trials: &[Trial],
) -> Result<ConfirmationOutcome, ConfirmError> {
    let presented_fp = fingerprint_of(presented);
    if presented_fp != locked.fingerprint {
        return Err(ConfirmError::FingerprintMismatch {
            locked: locked.fingerprint,
            presented: presented_fp,
        });
    }
    let h = &locked.hypothesis;
    for t in trials {
        if t.seed < CONFIRMATION_SEED_BASE || h.discovery_seeds.contains(&t.seed) {
            return Err(ConfirmError::DiscoverySeedReuse { seed: t.seed });
        }
    }
    if trials.len() as u64 != h.budget {
        return Err(ConfirmError::BudgetViolation {
            expected: h.budget,
            presented: trials.len() as u64,
        });
    }
    let expected: std::collections::BTreeSet<u64> =
        locked.confirmation_seeds().into_iter().collect();
    let mut seen: std::collections::BTreeSet<u64> = std::collections::BTreeSet::new();
    for t in trials {
        if !seen.insert(t.seed) {
            return Err(ConfirmError::DuplicateTrialSeed { seed: t.seed });
        }
        if !expected.contains(&t.seed) {
            return Err(ConfirmError::UnexpectedConfirmationSeed { seed: t.seed });
        }
    }
    let successes = trials.iter().filter(|t| t.pattern_present).count() as u64;
    // Exact rate comparison: successes/budget vs threshold_bp/10_000.
    let lhs = successes as u128 * THRESHOLD_SCALE_BP as u128;
    let rhs = h.threshold_bp as u128 * h.budget as u128;
    let confirmed = match h.direction {
        Direction::AtLeast => lhs >= rhs,
        Direction::AtMost => lhs <= rhs,
    };
    Ok(ConfirmationOutcome {
        verdict: if confirmed {
            Verdict::Confirmed
        } else {
            Verdict::Killed
        },
        successes,
        trials: h.budget,
        observed_rate_bp: (lhs / h.budget as u128) as u32,
        threshold_bp: h.threshold_bp,
        fingerprint: locked.fingerprint,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hypothesis() -> Hypothesis {
        Hypothesis {
            pattern_descriptor: "symbol-permutation collapse at n>=16".into(),
            threshold_bp: 8000,
            direction: Direction::AtLeast,
            budget: 20,
            discovery_seeds: vec![1, 2, 3, 1000],
        }
    }
    fn trials(locked: &LockedHypothesis, successes: usize) -> Vec<Trial> {
        locked
            .confirmation_seeds()
            .into_iter()
            .enumerate()
            .map(|(i, seed)| Trial {
                seed,
                pattern_present: i < successes,
            })
            .collect()
    }

    #[test]
    fn lock_fingerprint_deterministic_and_field_sensitive() {
        let a = lock_hypothesis(hypothesis()).unwrap();
        let b = lock_hypothesis(hypothesis()).unwrap();
        assert_eq!(a.fingerprint(), b.fingerprint());
        assert_eq!(a.fingerprint_hex().len(), 16);
        // Discovery-seed order is not part of the declaration.
        let mut reordered = hypothesis();
        reordered.discovery_seeds = vec![1000, 3, 2, 1];
        assert_eq!(
            lock_hypothesis(reordered).unwrap().fingerprint(),
            a.fingerprint()
        );
        // Every declared field moves the fingerprint.
        for mutate in [
            |h: &mut Hypothesis| h.pattern_descriptor.push('!'),
            |h: &mut Hypothesis| h.pattern_descriptor.push(' '),
            |h: &mut Hypothesis| h.threshold_bp = 7999,
            |h: &mut Hypothesis| h.direction = Direction::AtMost,
            |h: &mut Hypothesis| h.budget = 21,
            |h: &mut Hypothesis| h.discovery_seeds.push(4),
        ] {
            let mut h = hypothesis();
            mutate(&mut h);
            assert_ne!(lock_hypothesis(h).unwrap().fingerprint(), a.fingerprint());
        }
    }

    #[test]
    fn confirmation_seeds_disjoint_from_discovery_range() {
        let locked = lock_hypothesis(hypothesis()).unwrap();
        let seeds = locked.confirmation_seeds();
        assert_eq!(seeds.len(), 20);
        for s in &seeds {
            assert!(*s >= CONFIRMATION_SEED_BASE && *s < CONFIRMATION_SEED_LIMIT);
            assert!(!hypothesis().discovery_seeds.contains(s));
        }
        let unique: std::collections::BTreeSet<_> = seeds.iter().collect();
        assert_eq!(unique.len(), seeds.len(), "derived seeds distinct");
        // Deterministic: same lock, same seeds, any counter.
        assert_eq!(locked.confirmation_seed(0), seeds[0]);
        assert_eq!(
            locked.confirmation_seed(123_456),
            lock_hypothesis(hypothesis())
                .unwrap()
                .confirmation_seed(123_456)
        );
    }

    #[test]
    fn fuzz_seed_ranges_always_disjoint_and_distinct() {
        // Deterministic stream over descriptors/budgets: every
        // derived seed in [2^32, 2^33), distinct within budget,
        // never in the discovery range.
        let mut state = 0x1234_5678_9abc_def0u64;
        let mut next = move || {
            state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        for case in 0..300u64 {
            let budget = 1 + next() % 500;
            let h = Hypothesis {
                pattern_descriptor: format!("pattern-{case}-{}", next()),
                threshold_bp: (next() % 10_001) as u32,
                direction: if next() % 2 == 0 {
                    Direction::AtLeast
                } else {
                    Direction::AtMost
                },
                budget,
                discovery_seeds: (0..next() % 50).map(|i| i * 7919 % (1 << 31)).collect(),
            };
            // Discovery seeds above may repeat after the modulo;
            // dedup to a valid declaration.
            let mut h = h;
            h.discovery_seeds.sort_unstable();
            h.discovery_seeds.dedup();
            let locked = lock_hypothesis(h).unwrap();
            let seeds = locked.confirmation_seeds();
            assert_eq!(seeds.len() as u64, budget);
            let unique: std::collections::BTreeSet<_> = seeds.iter().collect();
            assert_eq!(unique.len(), seeds.len(), "case {case}");
            for s in &seeds {
                assert!(
                    *s >= CONFIRMATION_SEED_BASE && *s < CONFIRMATION_SEED_LIMIT,
                    "case {case} seed {s}"
                );
                assert!(!locked.hypothesis().discovery_seeds.contains(s));
            }
        }
    }

    #[test]
    fn confirm_and_kill_at_predeclared_threshold() {
        let locked = lock_hypothesis(hypothesis()).unwrap();
        // Threshold 80% of 20 = 16: equality confirms (inclusive).
        let out = locked.confirm(&hypothesis(), &trials(&locked, 16)).unwrap();
        assert_eq!(out.verdict, Verdict::Confirmed);
        assert_eq!(out.successes, 16);
        assert_eq!(out.trials, 20);
        assert_eq!(out.observed_rate_bp, 8000);
        // 15/20 = 75% < 80%: killed.
        let out = locked.confirm(&hypothesis(), &trials(&locked, 15)).unwrap();
        assert_eq!(out.verdict, Verdict::Killed);
        assert_eq!(out.observed_rate_bp, 7500);
        // Trial order does not matter; the seed set does.
        let mut shuffled = trials(&locked, 20);
        shuffled.reverse();
        assert_eq!(
            locked.confirm(&hypothesis(), &shuffled).unwrap().verdict,
            Verdict::Confirmed
        );
        // AtMost mirrors: threshold 20%, 4/20 confirms, 5/20 kills.
        let mut h = hypothesis();
        h.direction = Direction::AtMost;
        h.threshold_bp = 2000;
        let locked2 = lock_hypothesis(h.clone()).unwrap();
        assert_eq!(
            locked2.confirm(&h, &trials(&locked2, 4)).unwrap().verdict,
            Verdict::Confirmed
        );
        assert_eq!(
            locked2.confirm(&h, &trials(&locked2, 5)).unwrap().verdict,
            Verdict::Killed
        );
        // Exact fraction, not floored bp: budget 3, threshold
        // 3334 bp; 1/3 = 3333.33.. bp < 3334, killed, while
        // threshold 3333 bp confirms.
        for (threshold_bp, want) in [(3333u32, Verdict::Confirmed), (3334, Verdict::Killed)] {
            let mut h = hypothesis();
            h.budget = 3;
            h.threshold_bp = threshold_bp;
            let l = lock_hypothesis(h.clone()).unwrap();
            assert_eq!(l.confirm(&h, &trials(&l, 1)).unwrap().verdict, want);
        }
    }

    #[test]
    fn tamper_after_lock_rejected_for_every_field() {
        let locked = lock_hypothesis(hypothesis()).unwrap();
        let good_trials = trials(&locked, 20);
        for mutate in [
            |h: &mut Hypothesis| h.pattern_descriptor = "easier pattern".into(),
            |h: &mut Hypothesis| h.threshold_bp = 1000, // lower the bar
            |h: &mut Hypothesis| h.direction = Direction::AtMost,
            |h: &mut Hypothesis| h.budget = 5, // stop early
            |h: &mut Hypothesis| h.discovery_seeds.clear(), // hide discovery
            |h: &mut Hypothesis| h.discovery_seeds.push(999),
        ] {
            let mut presented = hypothesis();
            mutate(&mut presented);
            match locked.confirm(&presented, &good_trials) {
                Err(ConfirmError::FingerprintMismatch { locked: l, .. }) => {
                    assert_eq!(l, locked.fingerprint());
                }
                other => panic!("expected fingerprint mismatch, got {other:?}"),
            }
        }
    }

    #[test]
    fn discovery_seed_reuse_and_protocol_violations_rejected() {
        let locked = lock_hypothesis(hypothesis()).unwrap();
        // A locked discovery seed among the trials.
        let mut t = trials(&locked, 20);
        t[0].seed = 1000;
        assert_eq!(
            locked.confirm(&hypothesis(), &t),
            Err(ConfirmError::DiscoverySeedReuse { seed: 1000 })
        );
        // Any discovery-range seed, even one not in the locked set.
        let mut t = trials(&locked, 20);
        t[0].seed = 424242;
        assert_eq!(
            locked.confirm(&hypothesis(), &t),
            Err(ConfirmError::DiscoverySeedReuse { seed: 424242 })
        );
        // Incomplete confirmation (optional stopping).
        let t = trials(&locked, 20)[..19].to_vec();
        assert_eq!(
            locked.confirm(&hypothesis(), &t),
            Err(ConfirmError::BudgetViolation {
                expected: 20,
                presented: 19
            })
        );
        // Extra trial past the budget.
        let mut t = trials(&locked, 20);
        t.push(Trial {
            seed: locked.confirmation_seed(20),
            pattern_present: true,
        });
        assert_eq!(
            locked.confirm(&hypothesis(), &t),
            Err(ConfirmError::BudgetViolation {
                expected: 20,
                presented: 21
            })
        );
        // Confirmation-range seed that is not derived from this
        // commitment (swap in a seed from another lock).
        let mut other_h = hypothesis();
        other_h.pattern_descriptor = "different pattern".into();
        let other = lock_hypothesis(other_h).unwrap();
        let foreign = other
            .confirmation_seeds()
            .into_iter()
            .find(|s| !locked.confirmation_seeds().contains(s))
            .expect("different commitment, different seed set");
        let mut t = trials(&locked, 20);
        t[0].seed = foreign;
        assert_eq!(
            locked.confirm(&hypothesis(), &t),
            Err(ConfirmError::UnexpectedConfirmationSeed { seed: foreign })
        );
        // Duplicate seed (and therefore a missing one).
        let mut t = trials(&locked, 20);
        t[1].seed = t[0].seed;
        assert_eq!(
            locked.confirm(&hypothesis(), &t),
            Err(ConfirmError::DuplicateTrialSeed { seed: t[0].seed })
        );
    }

    #[test]
    fn invalid_declarations_rejected_at_lock() {
        let mut h = hypothesis();
        h.pattern_descriptor = "   ".into();
        assert_eq!(
            lock_hypothesis(h),
            Err(ConfirmError::EmptyPatternDescriptor)
        );
        let mut h = hypothesis();
        h.threshold_bp = 10_001;
        assert!(matches!(
            lock_hypothesis(h),
            Err(ConfirmError::ThresholdOutOfRange { .. })
        ));
        for budget in [0u64, MAX_CONFIRMATION_BUDGET + 1] {
            let mut h = hypothesis();
            h.budget = budget;
            assert!(matches!(
                lock_hypothesis(h),
                Err(ConfirmError::BudgetOutOfRange { .. })
            ));
        }
        // Discovery seed inside the confirmation range would
        // break disjointness: rejected at lock time.
        let mut h = hypothesis();
        h.discovery_seeds.push(CONFIRMATION_SEED_BASE);
        assert_eq!(
            lock_hypothesis(h),
            Err(ConfirmError::DiscoverySeedOutOfRange {
                seed: CONFIRMATION_SEED_BASE
            })
        );
        let mut h = hypothesis();
        h.discovery_seeds.push(2);
        assert_eq!(
            lock_hypothesis(h),
            Err(ConfirmError::DuplicateDiscoverySeed { seed: 2 })
        );
    }

    #[test]
    fn different_commitments_derive_different_seed_sets() {
        let a = lock_hypothesis(hypothesis()).unwrap();
        let mut h = hypothesis();
        h.pattern_descriptor = "another pattern entirely".into();
        let b = lock_hypothesis(h).unwrap();
        assert_ne!(a.confirmation_seeds(), b.confirmation_seeds());
        assert_ne!(a.confirmation_seed(0), b.confirmation_seed(0));
    }
}
