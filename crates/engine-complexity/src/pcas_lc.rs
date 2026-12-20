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
//! **Context binding (recommended path, v2).**
//! [`lock_hypothesis_bound`] additionally binds a versioned
//! [`LockContext`] into the commitment: engine version,
//! generator version and build id, task-family mix, size and
//! difficulty parameters, and the seed-derivation version,
//! method, and inputs (domain, counter start, stride).
//! [`confirm_bound`] re-validates the presented context and
//! loudly rejects any mismatch instead of scoring trials run
//! under a substituted context. The original
//! [`lock_hypothesis`]/[`confirm`] path is retained only for
//! compatibility and is explicitly **legacy/unbound**: it binds
//! the hypothesis alone, so the same hypothesis locks and
//! confirms identically under any family, size, generator
//! build, or seed-derivation rule (the K6d audit gap,
//! `rust/research/k6d-seed-grinding-audit-20261220.md` §2).
//! New confirmation work must use the bound path.
//!
//! Honest limits. Context binding fixes **post-lock context
//! substitution** only. It does not prevent pre-lock grinding:
//! without public randomness drawn after commitment, external
//! pre-registration, or a prior-lock registry, an operator can
//! still search candidate hypotheses and candidate contexts
//! offline and lock only the best-looking one, and nothing in
//! this module can detect that search. Binding also does not
//! prove the presented context strings truthfully describe the
//! generator that actually ran; it proves the confirmation was
//! scored against the context declared at lock time. The
//! fingerprint is a deterministic in-module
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
///
/// **Legacy/unbound:** this lock binds no generation context
/// (family, size, generator build, seed derivation). Prefer
/// [`LockedBoundHypothesis`] for any new confirmation.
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
    if h.threshold_bp > THRESHOLD_SCALE_BP
        || (h.direction == Direction::AtLeast && h.threshold_bp == 0)
        || (h.direction == Direction::AtMost && h.threshold_bp == THRESHOLD_SCALE_BP)
    {
        // A 0 bp AtLeast (or 100% AtMost) threshold confirms on
        // every possible outcome, including the pattern never
        // appearing: degenerate evidence, not a hypothesis.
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

/// Deterministic hash: FNV-1a 64 over the canonical encoding,
/// then a SplitMix64 avalanche finalizer. Not cryptographic.
fn hash_canonical(bytes: &[u8]) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for b in bytes {
        hash ^= *b as u64;
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    let mut z = hash.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn encode_string(bytes: &mut Vec<u8>, value: &str) {
    bytes.extend_from_slice(&(value.len() as u64).to_le_bytes());
    bytes.extend_from_slice(value.as_bytes());
}

/// Canonical hypothesis fields (no domain prefix): length-
/// prefixed descriptor, threshold, direction, budget, sorted
/// deduplicated discovery seeds.
fn encode_hypothesis_fields(bytes: &mut Vec<u8>, h: &Hypothesis) {
    encode_string(bytes, &h.pattern_descriptor);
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
    for seed in seeds {
        bytes.extend_from_slice(&seed.to_le_bytes());
    }
}

/// Canonical encoding + deterministic hash. Length-prefixed
/// fields, discovery seeds sorted, so two declarations
/// fingerprint equal iff they declare the same pattern bytes,
/// threshold, direction, budget, and discovery-seed set.
/// Legacy/unbound: no generation context is encoded.
fn fingerprint_of(h: &Hypothesis) -> u64 {
    let mut bytes: Vec<u8> = Vec::new();
    bytes.extend_from_slice(b"PCAS-LC-v1");
    encode_hypothesis_fields(&mut bytes, h);
    hash_canonical(&bytes)
}

/// **Legacy/unbound** lock (compatibility only; prefer
/// [`lock_hypothesis_bound`], which also binds the generation
/// context). Validate the declaration and return it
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
    /// Always `false`: the legacy lock binds no generation
    /// context. See [`LockedBoundHypothesis::is_context_bound`].
    pub fn is_context_bound(&self) -> bool {
        false
    }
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

/// **Legacy/unbound** confirmation (compatibility only; prefer
/// [`confirm_bound`]). Evaluate a locked hypothesis on
/// confirmation trials.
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
    // The fingerprint encoding dedups discovery seeds, so a
    // presented declaration with duplicate discovery seeds
    // fingerprints identically to the lock; validate the
    // presented declaration itself after the fingerprint check.
    validate(presented)?;
    evaluate_trials(
        &locked.hypothesis,
        locked.fingerprint,
        locked.confirmation_seeds(),
        trials,
    )
}

/// Shared protocol checks + threshold evaluation, after the
/// caller has verified the commitment (legacy or bound) and
/// validated the presented declaration: discovery-seed reuse,
/// exact budget, exact derived-seed set, then the threshold.
fn evaluate_trials(
    h: &Hypothesis,
    fingerprint: u64,
    expected_seeds: Vec<u64>,
    trials: &[Trial],
) -> Result<ConfirmationOutcome, ConfirmError> {
    let discovery: std::collections::BTreeSet<u64> = h.discovery_seeds.iter().copied().collect();
    for t in trials {
        if t.seed < CONFIRMATION_SEED_BASE || discovery.contains(&t.seed) {
            return Err(ConfirmError::DiscoverySeedReuse { seed: t.seed });
        }
    }
    if trials.len() as u64 != h.budget {
        return Err(ConfirmError::BudgetViolation {
            expected: h.budget,
            presented: trials.len() as u64,
        });
    }
    let expected: std::collections::BTreeSet<u64> = expected_seeds.into_iter().collect();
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
        fingerprint,
    })
}

// ---------------------------------------------------------------------
// Context-bound lock (v2) — the recommended path.
//
// Binds the generation context into the commitment so a
// confirmation cannot be scored under a substituted family mix,
// size/difficulty, generator/engine build, or seed-derivation
// rule. This fixes post-lock context substitution only; it does
// NOT prevent pre-lock grinding (searching candidate hypotheses
// or contexts before locking) and does not prove a weakness.
// Closing grinding needs public randomness drawn after
// commitment, external pre-registration, or a prior-lock
// registry — none of which this module provides.
// ---------------------------------------------------------------------

/// Version of the [`LockContext`] structure and its canonical
/// encoding. A context declaring any other version is rejected,
/// never silently reinterpreted.
pub const LOCK_CONTEXT_VERSION: u32 = 2;
/// Version of the seed-derivation rules understood by this
/// module. Any other declared version is rejected.
pub const SEED_DERIVATION_VERSION: u32 = 1;
/// Largest accepted length (bytes) of any context string field.
pub const MAX_CONTEXT_STRING_LEN: usize = 256;
/// Largest accepted number of family-mix entries.
pub const MAX_FAMILY_MIX_ENTRIES: usize = 64;
/// Largest accepted number of extra size/difficulty parameters.
pub const MAX_SIZE_PARAM_ENTRIES: usize = 64;

/// One task family and its declared share of the confirmation
/// block, in basis points. Shares across the mix must sum to
/// exactly 10_000.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FamilyShare {
    /// Family name, fingerprinted byte-for-byte. Non-empty.
    pub family: String,
    /// Declared share, `1..=10_000` basis points.
    pub weight_bp: u32,
}

/// Size and difficulty parameters the confirmation tasks are
/// generated under.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SizeDifficulty {
    /// Task width; must be at least 1.
    pub width: u32,
    /// Task height; must be at least 1.
    pub height: u32,
    /// Difficulty level; must be at least 1.
    pub difficulty_level: u32,
    /// Further named parameters (e.g. givens, depth), each key
    /// unique and non-empty, each value non-empty. Order is not
    /// part of the context; the canonical encoding sorts by key.
    pub extra_params: Vec<(String, String)>,
}

/// How confirmation seeds are derived from the bound
/// fingerprint. Both methods keep seeds in `[2^32, 2^33)` and
/// distinct within the budget (odd stride is injective mod
/// `2^32`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SeedDerivationMethod {
    /// `2^32 + ((fingerprint_low32 + counter_start + counter)
    /// mod 2^32)`; requires `stride == 1`.
    Consecutive,
    /// `2^32 + ((fingerprint_low32 + counter_start + counter *
    /// stride) mod 2^32)`; requires an odd `stride > 1`.
    Strided,
}

/// Seed-derivation rule and inputs, bound into the commitment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeedDerivation {
    /// Must equal [`SEED_DERIVATION_VERSION`].
    pub version: u32,
    /// Derivation method actually used for the seed block.
    pub method: SeedDerivationMethod,
    /// Domain-separation label for this derivation. Non-empty.
    pub domain: String,
    /// First counter value; the declared counter range
    /// `counter_start ..= counter_start + (budget - 1) * stride`
    /// must fit in `u32` without wrapping.
    pub counter_start: u32,
    /// Counter stride; odd, and `1` iff the method is
    /// [`SeedDerivationMethod::Consecutive`].
    pub stride: u32,
}

/// The generation context bound into a v2 lock: which engine and
/// generator build, which task families in which proportions,
/// at what size/difficulty, with seeds derived how. Every field
/// is part of the canonical encoding and fingerprint.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockContext {
    /// Must equal [`LOCK_CONTEXT_VERSION`].
    pub context_version: u32,
    /// Engine version string, e.g. `"mizan-engine 0.1.0"`.
    pub engine_version: String,
    /// Generator version string.
    pub generator_version: String,
    /// Generator build identifier (build hash / commit id).
    pub generator_build_id: String,
    /// Task-family mix; non-empty, shares sum to 10_000 bp.
    /// Order is not part of the context.
    pub family_mix: Vec<FamilyShare>,
    /// Size/difficulty parameters.
    pub size_difficulty: SizeDifficulty,
    /// Seed-derivation version, method, and inputs.
    pub seed_derivation: SeedDerivation,
}

/// Why a [`LockContext`] is malformed. A malformed context is
/// rejected at lock and at confirm, never scored.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContextError {
    /// Declared context version is not understood here.
    UnsupportedContextVersion {
        /// Version presented.
        presented: u32,
        /// Version this module binds.
        supported: u32,
    },
    /// A required string field is empty after trimming.
    EmptyField {
        /// Which field.
        field: &'static str,
    },
    /// A string field exceeds [`MAX_CONTEXT_STRING_LEN`].
    FieldTooLong {
        /// Which field.
        field: &'static str,
        /// Cap in bytes.
        max: usize,
    },
    /// A string field contains a control character.
    ControlCharacter {
        /// Which field.
        field: &'static str,
    },
    /// Family mix is structurally invalid.
    InvalidFamilyMix {
        /// What is wrong.
        reason: &'static str,
    },
    /// Size/difficulty parameters are structurally invalid.
    InvalidSizeDifficulty {
        /// What is wrong.
        reason: &'static str,
    },
    /// Declared seed-derivation version is not understood here.
    UnsupportedSeedDerivationVersion {
        /// Version presented.
        presented: u32,
        /// Version this module implements.
        supported: u32,
    },
    /// Seed-derivation inputs are structurally invalid.
    InvalidSeedDerivation {
        /// What is wrong.
        reason: &'static str,
    },
}

impl std::fmt::Display for ContextError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ContextError::UnsupportedContextVersion { presented, supported } => write!(
                f,
                "unsupported lock-context version {presented}; this module binds version {supported}"
            ),
            ContextError::EmptyField { field } => {
                write!(f, "lock-context field {field} must be non-empty")
            }
            ContextError::FieldTooLong { field, max } => {
                write!(f, "lock-context field {field} exceeds {max} bytes")
            }
            ContextError::ControlCharacter { field } => {
                write!(f, "lock-context field {field} contains a control character")
            }
            ContextError::InvalidFamilyMix { reason } => {
                write!(f, "invalid family mix: {reason}")
            }
            ContextError::InvalidSizeDifficulty { reason } => {
                write!(f, "invalid size/difficulty parameters: {reason}")
            }
            ContextError::UnsupportedSeedDerivationVersion { presented, supported } => write!(
                f,
                "unsupported seed-derivation version {presented}; this module implements version {supported}"
            ),
            ContextError::InvalidSeedDerivation { reason } => {
                write!(f, "invalid seed derivation: {reason}")
            }
        }
    }
}
impl std::error::Error for ContextError {}

/// Why a bound lock or bound confirmation was rejected. Wraps
/// the legacy [`ConfirmError`] so existing callers' exhaustive
/// matches on it are untouched.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundLockError {
    /// Hypothesis declaration or trial protocol violation.
    Hypothesis(ConfirmError),
    /// Presented context is malformed.
    Context(ContextError),
    /// Presented context is well-formed but is not the locked
    /// context: post-lock context substitution, rejected loudly
    /// and never scored.
    ContextMismatch {
        /// Context fingerprint recorded at lock time.
        locked_context_fingerprint: u64,
        /// Context fingerprint of the presented context.
        presented_context_fingerprint: u64,
    },
}

impl std::fmt::Display for BoundLockError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            BoundLockError::Hypothesis(e) => write!(f, "{e}"),
            BoundLockError::Context(e) => write!(f, "{e}"),
            BoundLockError::ContextMismatch {
                locked_context_fingerprint,
                presented_context_fingerprint,
            } => write!(
                f,
                "confirmation context does not match locked context: locked {locked_context_fingerprint:016x}, presented {presented_context_fingerprint:016x}; refusing to score under a substituted context"
            ),
        }
    }
}
impl std::error::Error for BoundLockError {}
impl From<ConfirmError> for BoundLockError {
    fn from(e: ConfirmError) -> Self {
        BoundLockError::Hypothesis(e)
    }
}
impl From<ContextError> for BoundLockError {
    fn from(e: ContextError) -> Self {
        BoundLockError::Context(e)
    }
}

fn validate_context_string(field: &'static str, value: &str) -> Result<(), ContextError> {
    if value.trim().is_empty() {
        return Err(ContextError::EmptyField { field });
    }
    if value.len() > MAX_CONTEXT_STRING_LEN {
        return Err(ContextError::FieldTooLong {
            field,
            max: MAX_CONTEXT_STRING_LEN,
        });
    }
    if value.chars().any(|c| c.is_control()) {
        return Err(ContextError::ControlCharacter { field });
    }
    Ok(())
}

impl LockContext {
    /// Validate the context structure (everything except the
    /// budget-dependent counter-range check, which
    /// [`lock_hypothesis_bound`] and [`confirm_bound`] apply).
    pub fn validate(&self) -> Result<(), ContextError> {
        if self.context_version != LOCK_CONTEXT_VERSION {
            return Err(ContextError::UnsupportedContextVersion {
                presented: self.context_version,
                supported: LOCK_CONTEXT_VERSION,
            });
        }
        validate_context_string("engine_version", &self.engine_version)?;
        validate_context_string("generator_version", &self.generator_version)?;
        validate_context_string("generator_build_id", &self.generator_build_id)?;
        // Family mix.
        if self.family_mix.is_empty() {
            return Err(ContextError::InvalidFamilyMix {
                reason: "family mix must declare at least one family",
            });
        }
        if self.family_mix.len() > MAX_FAMILY_MIX_ENTRIES {
            return Err(ContextError::InvalidFamilyMix {
                reason: "family mix has too many entries",
            });
        }
        let mut names: Vec<&str> = Vec::new();
        let mut total_bp: u64 = 0;
        for share in &self.family_mix {
            validate_context_string("family_mix.family", &share.family)?;
            if share.weight_bp == 0 || share.weight_bp > THRESHOLD_SCALE_BP {
                return Err(ContextError::InvalidFamilyMix {
                    reason: "each family weight must be within 1..=10000 bp",
                });
            }
            if names.contains(&share.family.as_str()) {
                return Err(ContextError::InvalidFamilyMix {
                    reason: "duplicate family in mix",
                });
            }
            names.push(&share.family);
            total_bp += share.weight_bp as u64;
        }
        if total_bp != THRESHOLD_SCALE_BP as u64 {
            return Err(ContextError::InvalidFamilyMix {
                reason: "family weights must sum to exactly 10000 bp",
            });
        }
        // Size / difficulty.
        let sd = &self.size_difficulty;
        if sd.width == 0 || sd.height == 0 {
            return Err(ContextError::InvalidSizeDifficulty {
                reason: "width and height must be at least 1",
            });
        }
        if sd.difficulty_level == 0 {
            return Err(ContextError::InvalidSizeDifficulty {
                reason: "difficulty level must be at least 1",
            });
        }
        if sd.extra_params.len() > MAX_SIZE_PARAM_ENTRIES {
            return Err(ContextError::InvalidSizeDifficulty {
                reason: "too many extra size/difficulty parameters",
            });
        }
        let mut keys: Vec<&str> = Vec::new();
        for (key, value) in &sd.extra_params {
            validate_context_string("size_difficulty.extra_params.key", key)?;
            validate_context_string("size_difficulty.extra_params.value", value)?;
            if keys.contains(&key.as_str()) {
                return Err(ContextError::InvalidSizeDifficulty {
                    reason: "duplicate extra parameter key",
                });
            }
            keys.push(key);
        }
        // Seed derivation.
        let der = &self.seed_derivation;
        if der.version != SEED_DERIVATION_VERSION {
            return Err(ContextError::UnsupportedSeedDerivationVersion {
                presented: der.version,
                supported: SEED_DERIVATION_VERSION,
            });
        }
        validate_context_string("seed_derivation.domain", &der.domain)?;
        if der.stride == 0 || der.stride.is_multiple_of(2) {
            return Err(ContextError::InvalidSeedDerivation {
                reason: "stride must be odd so derived seeds stay distinct",
            });
        }
        match der.method {
            SeedDerivationMethod::Consecutive if der.stride != 1 => {
                return Err(ContextError::InvalidSeedDerivation {
                    reason: "consecutive derivation requires stride 1",
                });
            }
            SeedDerivationMethod::Strided if der.stride == 1 => {
                return Err(ContextError::InvalidSeedDerivation {
                    reason: "strided derivation requires an odd stride above 1",
                });
            }
            _ => {}
        }
        Ok(())
    }

    /// [`LockContext::validate`] plus the budget-dependent
    /// check that the declared counter range fits in `u32`
    /// without wrapping.
    fn validate_for_budget(&self, budget: u64) -> Result<(), ContextError> {
        self.validate()?;
        let der = &self.seed_derivation;
        let last = der.counter_start as u64 + budget.saturating_sub(1) * der.stride as u64;
        if last > u32::MAX as u64 {
            return Err(ContextError::InvalidSeedDerivation {
                reason: "counter range exceeds u32 for the locked budget",
            });
        }
        Ok(())
    }

    /// Canonical form: family mix sorted by family name, extra
    /// parameters sorted by key. String fields stay byte-exact.
    fn normalized(&self) -> LockContext {
        let mut ctx = self.clone();
        ctx.family_mix.sort_by(|a, b| a.family.cmp(&b.family));
        ctx.size_difficulty
            .extra_params
            .sort_by(|a, b| a.0.cmp(&b.0));
        ctx
    }

    /// Fingerprint of the context alone (canonical encoding,
    /// order-insensitive in family mix and extra parameters).
    pub fn context_fingerprint(&self) -> Result<u64, ContextError> {
        self.validate()?;
        let mut bytes: Vec<u8> = Vec::new();
        bytes.extend_from_slice(b"PCAS-LC-context-v2");
        encode_context_fields(&mut bytes, &self.normalized());
        Ok(hash_canonical(&bytes))
    }
}

/// Canonical context fields in fixed order. `ctx` must already
/// be normalized. Every declared field is encoded, length-
/// prefixed where variable-size, so changing any field changes
/// the encoding.
fn encode_context_fields(bytes: &mut Vec<u8>, ctx: &LockContext) {
    bytes.extend_from_slice(&ctx.context_version.to_le_bytes());
    encode_string(bytes, &ctx.engine_version);
    encode_string(bytes, &ctx.generator_version);
    encode_string(bytes, &ctx.generator_build_id);
    bytes.extend_from_slice(&(ctx.family_mix.len() as u64).to_le_bytes());
    for share in &ctx.family_mix {
        encode_string(bytes, &share.family);
        bytes.extend_from_slice(&share.weight_bp.to_le_bytes());
    }
    let sd = &ctx.size_difficulty;
    bytes.extend_from_slice(&sd.width.to_le_bytes());
    bytes.extend_from_slice(&sd.height.to_le_bytes());
    bytes.extend_from_slice(&sd.difficulty_level.to_le_bytes());
    bytes.extend_from_slice(&(sd.extra_params.len() as u64).to_le_bytes());
    for (key, value) in &sd.extra_params {
        encode_string(bytes, key);
        encode_string(bytes, value);
    }
    let der = &ctx.seed_derivation;
    bytes.extend_from_slice(&der.version.to_le_bytes());
    bytes.push(match der.method {
        SeedDerivationMethod::Consecutive => 0,
        SeedDerivationMethod::Strided => 1,
    });
    encode_string(bytes, &der.domain);
    bytes.extend_from_slice(&der.counter_start.to_le_bytes());
    bytes.extend_from_slice(&der.stride.to_le_bytes());
}

/// Bound commitment fingerprint over hypothesis + context.
fn bound_fingerprint_of(h: &Hypothesis, normalized_ctx: &LockContext) -> u64 {
    let mut bytes: Vec<u8> = Vec::new();
    bytes.extend_from_slice(b"PCAS-LC-v2-bound");
    encode_hypothesis_fields(&mut bytes, h);
    encode_context_fields(&mut bytes, normalized_ctx);
    hash_canonical(&bytes)
}

/// A context-bound locked hypothesis (v2, recommended).
/// Construct only via [`lock_hypothesis_bound`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockedBoundHypothesis {
    hypothesis: Hypothesis,
    context: LockContext,
    fingerprint: u64,
    context_fingerprint: u64,
}

/// Lock a hypothesis together with its generation context
/// (**recommended path**). The commitment fingerprint binds
/// both; [`confirm_bound`] rejects any presented context that
/// differs from the locked one. Record the fingerprint
/// externally at this moment — binding detects substitution
/// against the lock presented, it cannot prove which lock came
/// first, and it does not prevent searching candidate contexts
/// before locking.
pub fn lock_hypothesis_bound(
    hypothesis: Hypothesis,
    context: LockContext,
) -> Result<LockedBoundHypothesis, BoundLockError> {
    validate(&hypothesis)?;
    context.validate_for_budget(hypothesis.budget)?;
    let context = context.normalized();
    let context_fingerprint = context.context_fingerprint()?;
    let fingerprint = bound_fingerprint_of(&hypothesis, &context);
    Ok(LockedBoundHypothesis {
        hypothesis,
        context,
        fingerprint,
        context_fingerprint,
    })
}

impl LockedBoundHypothesis {
    /// Always `true`: this lock binds its generation context.
    pub fn is_context_bound(&self) -> bool {
        true
    }
    /// Bound commitment fingerprint recorded at lock time.
    pub fn fingerprint(&self) -> u64 {
        self.fingerprint
    }
    /// Fingerprint as 16 hex digits, for external records.
    pub fn fingerprint_hex(&self) -> String {
        format!("{:016x}", self.fingerprint)
    }
    /// Fingerprint of the locked context alone.
    pub fn context_fingerprint(&self) -> u64 {
        self.context_fingerprint
    }
    /// The locked declaration.
    pub fn hypothesis(&self) -> &Hypothesis {
        &self.hypothesis
    }
    /// The locked context, in canonical (normalized) form.
    pub fn context(&self) -> &LockContext {
        &self.context
    }
    /// Confirmation seed for `counter`, derived by the locked
    /// seed-derivation rule from the bound fingerprint: in
    /// `[2^32, 2^33)`, disjoint from every discovery seed, and
    /// distinct across counters within the budget.
    pub fn confirmation_seed(&self, counter: u64) -> u64 {
        let der = &self.context.seed_derivation;
        let offset = (self.fingerprint as u32)
            .wrapping_add(der.counter_start)
            .wrapping_add((counter as u32).wrapping_mul(der.stride));
        CONFIRMATION_SEED_BASE + offset as u64
    }
    /// All derived confirmation seeds, counters `0..budget`.
    pub fn confirmation_seeds(&self) -> Vec<u64> {
        (0..self.hypothesis.budget)
            .map(|c| self.confirmation_seed(c))
            .collect()
    }
    /// Method form of [`confirm_bound`].
    pub fn confirm(
        &self,
        presented: &Hypothesis,
        presented_context: &LockContext,
        trials: &[Trial],
    ) -> Result<ConfirmationOutcome, BoundLockError> {
        confirm_bound(self, presented, presented_context, trials)
    }
}

/// Evaluate a context-bound locked hypothesis.
///
/// Order of checks: presented context well-formed (malformed
/// contexts are rejected, never scored), presented context
/// identical to the locked context (any substitution of engine
/// or generator version/build, family mix, size/difficulty, or
/// seed-derivation version/method/inputs is a loud
/// [`BoundLockError::ContextMismatch`]), bound fingerprint
/// match, presented declaration valid, then the shared trial
/// protocol (discovery-seed reuse, exact budget, exact derived
/// seed set) and threshold evaluation.
pub fn confirm_bound(
    locked: &LockedBoundHypothesis,
    presented: &Hypothesis,
    presented_context: &LockContext,
    trials: &[Trial],
) -> Result<ConfirmationOutcome, BoundLockError> {
    presented_context.validate_for_budget(locked.hypothesis.budget)?;
    let presented_context = presented_context.normalized();
    if presented_context != locked.context {
        return Err(BoundLockError::ContextMismatch {
            locked_context_fingerprint: locked.context_fingerprint,
            presented_context_fingerprint: presented_context.context_fingerprint()?,
        });
    }
    let presented_fp = bound_fingerprint_of(presented, &presented_context);
    if presented_fp != locked.fingerprint {
        return Err(BoundLockError::Hypothesis(
            ConfirmError::FingerprintMismatch {
                locked: locked.fingerprint,
                presented: presented_fp,
            },
        ));
    }
    validate(presented)?;
    Ok(evaluate_trials(
        &locked.hypothesis,
        locked.fingerprint,
        locked.confirmation_seeds(),
        trials,
    )?)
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

#[cfg(test)]
mod audit_tests {
    use super::*;

    fn mk(threshold_bp: u32, direction: Direction) -> Hypothesis {
        Hypothesis {
            pattern_descriptor: "p".into(),
            threshold_bp,
            direction,
            budget: 4,
            discovery_seeds: vec![1, 2],
        }
    }

    #[test]
    fn audit_degenerate_thresholds_and_duplicate_presented_seeds() {
        assert!(lock_hypothesis(mk(0, Direction::AtLeast)).is_err());
        assert!(lock_hypothesis(mk(10_000, Direction::AtMost)).is_err());
        // Boundary thresholds that can still kill stay lockable.
        assert!(lock_hypothesis(mk(10_000, Direction::AtLeast)).is_ok());
        assert!(lock_hypothesis(mk(0, Direction::AtMost)).is_ok());
        let locked = lock_hypothesis(mk(5000, Direction::AtLeast)).unwrap();
        let mut dup = mk(5000, Direction::AtLeast);
        dup.discovery_seeds = vec![1, 1, 2];
        let trials: Vec<Trial> = locked
            .confirmation_seeds()
            .into_iter()
            .map(|seed| Trial {
                seed,
                pattern_present: true,
            })
            .collect();
        assert_eq!(
            locked.confirm(&dup, &trials),
            Err(ConfirmError::DuplicateDiscoverySeed { seed: 1 })
        );
    }

    #[test]
    fn audit_valid_input_fingerprint_pinned() {
        // Representative valid outputs across the witness
        // family, hashed before the audit fixes
        // (FNV-1a 0415896347e4dbae, 2824 bytes). Tightening
        // must not change valid-input output bytes.
        use crate::dual_witness::{
            compare_models, consistency, generation_guidance, DeviationProfile, DualWitness,
        };
        use crate::syndrome_witness::syndrome_witness_from_json;
        use crate::unified_witness::{compare_previous, HybridWitness};
        use engine_text::custom::JsonValue;
        let j = |s: &str| JsonValue::parse(s).unwrap();
        let mut fp = String::new();
        fp.push_str(
            &syndrome_witness_from_json(&j(
                r#"{"mode":"generate","seed":42,"n":12,"q":101,"r":6}"#,
            ))
            .unwrap(),
        );
        fp.push_str(
            &syndrome_witness_from_json(&j(
                r#"{"mode":"verify_unique","seed":42,"n":12,"q":101,"r":6}"#,
            ))
            .unwrap(),
        );
        fp.push_str(
            &syndrome_witness_from_json(&j(r#"{"mode":"attack","seed":5,"n":10,"q":101,"r":4}"#))
                .unwrap(),
        );
        fp.push_str(
            &syndrome_witness_from_json(&j(
                r#"{"mode":"puncture","seed":11,"n":4,"q":5,"r":2,"index":1}"#,
            ))
            .unwrap(),
        );
        let dw = DualWitness::generate(42, 6, 9).unwrap();
        let mut ans = dw.witness.clone();
        ans.swap(0, 2);
        fp.push_str(&format!(
            "{:?}{:?}{:?}",
            dw.score(&ans).unwrap(),
            dw.margin_exact(),
            dw.floor()
        ));
        let hy = HybridWitness::generate(7, 8, 9, 3).unwrap();
        let mut ha = hy.dual.witness.clone();
        ha.swap(1, 3);
        fp.push_str(&format!("{:?}", hy.score(&ha).unwrap()));
        fp.push_str(&format!("{:?}", compare_previous(3, 6).unwrap()));
        let prof = vec![
            DeviationProfile::new("dual-cycle", 0, 10, vec![0, 0]).unwrap(),
            DeviationProfile::new("dual-cycle", 6, 10, vec![2, 0]).unwrap(),
        ];
        fp.push_str(&format!(
            "{:?}{:?}{:?}",
            compare_models(&prof, &prof).unwrap(),
            consistency(&prof).unwrap(),
            generation_guidance(&prof)
        ));
        let hyp = Hypothesis {
            pattern_descriptor: "pat".into(),
            threshold_bp: 8000,
            direction: Direction::AtLeast,
            budget: 20,
            discovery_seeds: vec![1, 2, 3],
        };
        let locked = lock_hypothesis(hyp.clone()).unwrap();
        let trials: Vec<Trial> = locked
            .confirmation_seeds()
            .into_iter()
            .enumerate()
            .map(|(i, seed)| Trial {
                seed,
                pattern_present: i < 16,
            })
            .collect();
        fp.push_str(&format!(
            "{:?}{}",
            locked.confirm(&hyp, &trials).unwrap(),
            locked.fingerprint_hex()
        ));
        assert_eq!(fp.len(), 2824);
        let mut hash: u64 = 0xcbf29ce484222325;
        for b in fp.bytes() {
            hash ^= b as u64;
            hash = hash.wrapping_mul(0x100000001b3);
        }
        assert_eq!(hash, 0x0415_8963_47e4_dbae);
    }
}

#[cfg(test)]
mod context_binding_tests {
    use super::*;

    type ContextMutation = (&'static str, Box<dyn Fn(&mut LockContext)>);

    fn hypothesis() -> Hypothesis {
        Hypothesis {
            pattern_descriptor: "symbol-permutation collapse at n>=16".into(),
            threshold_bp: 8000,
            direction: Direction::AtLeast,
            budget: 20,
            discovery_seeds: vec![1, 2, 3, 1000],
        }
    }

    fn context() -> LockContext {
        LockContext {
            context_version: LOCK_CONTEXT_VERSION,
            engine_version: "mizan-engine 0.1.0".into(),
            generator_version: "propagation-generator 3".into(),
            generator_build_id: "build-2026-12-20-a".into(),
            family_mix: vec![
                FamilyShare {
                    family: "symmetry".into(),
                    weight_bp: 5000,
                },
                FamilyShare {
                    family: "tiling".into(),
                    weight_bp: 5000,
                },
            ],
            size_difficulty: SizeDifficulty {
                width: 13,
                height: 13,
                difficulty_level: 4,
                // Canonical (key-sorted) order, as stored by the lock.
                extra_params: vec![("depth".into(), "2".into()), ("givens".into(), "12".into())],
            },
            seed_derivation: SeedDerivation {
                version: SEED_DERIVATION_VERSION,
                method: SeedDerivationMethod::Consecutive,
                domain: "pcas-lc-confirmation".into(),
                counter_start: 0,
                stride: 1,
            },
        }
    }

    fn bound_trials(locked: &LockedBoundHypothesis, successes: usize) -> Vec<Trial> {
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
    fn bound_identical_context_confirms_and_every_context_field_is_bound() {
        let locked = lock_hypothesis_bound(hypothesis(), context()).unwrap();
        assert!(locked.is_context_bound());
        assert_eq!(locked.context(), &context());
        // Identical presented context confirms (16/20 = 80%).
        let out = locked
            .confirm(&hypothesis(), &context(), &bound_trials(&locked, 16))
            .unwrap();
        assert_eq!(out.verdict, Verdict::Confirmed);
        assert_eq!(out.fingerprint, locked.fingerprint());
        // Canonical order-insensitivity: family-mix and extra-param
        // order are presentation, not context.
        let mut reordered = context();
        reordered.family_mix.reverse();
        reordered.size_difficulty.extra_params.reverse();
        assert_eq!(
            lock_hypothesis_bound(hypothesis(), reordered.clone())
                .unwrap()
                .fingerprint(),
            locked.fingerprint()
        );
        assert!(locked
            .confirm(&hypothesis(), &reordered, &bound_trials(&locked, 16))
            .is_ok());

        // Adversarial reproduction of the K6d gap, counted: under the
        // legacy unbound lock these 12 context substitutions were
        // invisible (same hypothesis, same fingerprint, confirm had
        // no context to check). The bound lock must move the
        // fingerprint and loudly reject each at confirm time.
        let legacy = lock_hypothesis(hypothesis()).unwrap();
        assert!(!legacy.is_context_bound());
        let mutations: Vec<ContextMutation> = vec![
            (
                "engine_version",
                Box::new(|c: &mut LockContext| c.engine_version = "mizan-engine 0.2.0".into()),
            ),
            (
                "generator_version",
                Box::new(|c: &mut LockContext| {
                    c.generator_version = "propagation-generator 4".into()
                }),
            ),
            (
                "generator_build_id",
                Box::new(|c: &mut LockContext| c.generator_build_id = "build-2026-12-20-b".into()),
            ),
            (
                "family_mix_weights",
                Box::new(|c: &mut LockContext| {
                    c.family_mix[0].weight_bp = 8500;
                    c.family_mix[1].weight_bp = 1500;
                }),
            ),
            (
                "family_name",
                Box::new(|c: &mut LockContext| c.family_mix[1].family = "relational".into()),
            ),
            (
                "width",
                Box::new(|c: &mut LockContext| c.size_difficulty.width = 41),
            ),
            (
                "height",
                Box::new(|c: &mut LockContext| c.size_difficulty.height = 41),
            ),
            (
                "difficulty_level",
                Box::new(|c: &mut LockContext| c.size_difficulty.difficulty_level = 9),
            ),
            (
                "extra_param",
                Box::new(|c: &mut LockContext| c.size_difficulty.extra_params[0].1 = "4".into()),
            ),
            (
                "seed_domain",
                Box::new(|c: &mut LockContext| c.seed_derivation.domain = "other-domain".into()),
            ),
            (
                "seed_counter_start",
                Box::new(|c: &mut LockContext| c.seed_derivation.counter_start = 100),
            ),
            (
                "seed_method_stride",
                Box::new(|c: &mut LockContext| {
                    c.seed_derivation.method = SeedDerivationMethod::Strided;
                    c.seed_derivation.stride = 3;
                }),
            ),
        ];
        assert_eq!(mutations.len(), 12);
        for (name, mutate) in mutations {
            let mut changed = context();
            mutate(&mut changed);
            // Legacy: fingerprint cannot see the substitution at all.
            assert_eq!(
                lock_hypothesis(hypothesis()).unwrap().fingerprint(),
                legacy.fingerprint(),
                "{name}"
            );
            // Bound: different fingerprint, different context
            // fingerprint, confirm rejects as context mismatch.
            let relocked = lock_hypothesis_bound(hypothesis(), changed.clone()).unwrap();
            assert_ne!(relocked.fingerprint(), locked.fingerprint(), "{name}");
            assert_ne!(
                changed.context_fingerprint().unwrap(),
                context().context_fingerprint().unwrap(),
                "{name}"
            );
            match locked.confirm(&hypothesis(), &changed, &bound_trials(&locked, 20)) {
                Err(BoundLockError::ContextMismatch { .. }) => {}
                other => panic!("{name}: expected context mismatch, got {other:?}"),
            }
        }
        // Version substitutions are rejected, not silently accepted.
        for mutate in [
            |c: &mut LockContext| c.context_version = LOCK_CONTEXT_VERSION + 1,
            |c: &mut LockContext| c.seed_derivation.version = SEED_DERIVATION_VERSION + 1,
        ] {
            let mut changed = context();
            mutate(&mut changed);
            assert!(matches!(
                lock_hypothesis_bound(hypothesis(), changed.clone()),
                Err(BoundLockError::Context(_))
            ));
            assert!(matches!(
                locked.confirm(&hypothesis(), &changed, &bound_trials(&locked, 20)),
                Err(BoundLockError::Context(_))
            ));
        }
        // Bound fingerprint is a different commitment from legacy.
        assert_ne!(locked.fingerprint(), legacy.fingerprint());
        // Deterministic.
        assert_eq!(
            lock_hypothesis_bound(hypothesis(), context())
                .unwrap()
                .fingerprint(),
            locked.fingerprint()
        );
    }

    #[test]
    fn malformed_contexts_rejected_at_lock_and_confirm() {
        let locked = lock_hypothesis_bound(hypothesis(), context()).unwrap();
        let cases: Vec<ContextMutation> = vec![
            (
                "empty engine_version",
                Box::new(|c: &mut LockContext| c.engine_version = "  ".into()),
            ),
            (
                "empty generator_version",
                Box::new(|c: &mut LockContext| c.generator_version = String::new()),
            ),
            (
                "empty generator_build_id",
                Box::new(|c: &mut LockContext| c.generator_build_id = " ".into()),
            ),
            (
                "control char",
                Box::new(|c: &mut LockContext| c.engine_version = "eng\nine".into()),
            ),
            (
                "too long",
                Box::new(|c: &mut LockContext| {
                    c.engine_version = "x".repeat(MAX_CONTEXT_STRING_LEN + 1)
                }),
            ),
            (
                "empty family mix",
                Box::new(|c: &mut LockContext| c.family_mix.clear()),
            ),
            (
                "weights do not sum",
                Box::new(|c: &mut LockContext| c.family_mix[0].weight_bp = 4999),
            ),
            (
                "zero weight",
                Box::new(|c: &mut LockContext| {
                    c.family_mix[0].weight_bp = 0;
                    c.family_mix[1].weight_bp = 10_000;
                }),
            ),
            (
                "duplicate family",
                Box::new(|c: &mut LockContext| c.family_mix[1].family = "symmetry".into()),
            ),
            (
                "empty family",
                Box::new(|c: &mut LockContext| c.family_mix[0].family = " ".into()),
            ),
            (
                "width zero",
                Box::new(|c: &mut LockContext| c.size_difficulty.width = 0),
            ),
            (
                "height zero",
                Box::new(|c: &mut LockContext| c.size_difficulty.height = 0),
            ),
            (
                "difficulty zero",
                Box::new(|c: &mut LockContext| c.size_difficulty.difficulty_level = 0),
            ),
            (
                "duplicate extra key",
                Box::new(|c: &mut LockContext| {
                    c.size_difficulty
                        .extra_params
                        .push(("givens".into(), "9".into()))
                }),
            ),
            (
                "empty extra key",
                Box::new(|c: &mut LockContext| c.size_difficulty.extra_params[0].0 = " ".into()),
            ),
            (
                "empty extra value",
                Box::new(|c: &mut LockContext| c.size_difficulty.extra_params[0].1 = String::new()),
            ),
            (
                "empty seed domain",
                Box::new(|c: &mut LockContext| c.seed_derivation.domain = "  ".into()),
            ),
            (
                "even stride",
                Box::new(|c: &mut LockContext| {
                    c.seed_derivation.method = SeedDerivationMethod::Strided;
                    c.seed_derivation.stride = 4;
                }),
            ),
            (
                "consecutive stride not 1",
                Box::new(|c: &mut LockContext| c.seed_derivation.stride = 3),
            ),
            (
                "counter range overflow",
                Box::new(|c: &mut LockContext| {
                    c.seed_derivation.counter_start = u32::MAX;
                }),
            ),
        ];
        assert_eq!(cases.len(), 20);
        for (name, mutate) in cases {
            let mut bad = context();
            mutate(&mut bad);
            assert!(
                matches!(
                    lock_hypothesis_bound(hypothesis(), bad.clone()),
                    Err(BoundLockError::Context(_))
                ),
                "{name}: lock must reject"
            );
            assert!(
                matches!(
                    locked.confirm(&hypothesis(), &bad, &bound_trials(&locked, 20)),
                    Err(BoundLockError::Context(_))
                ),
                "{name}: confirm must reject"
            );
        }
    }

    #[test]
    fn bound_confirm_keeps_protocol_checks_and_seed_disjointness() {
        for method_stride in [
            (SeedDerivationMethod::Consecutive, 1u32),
            (SeedDerivationMethod::Strided, 3),
        ] {
            let mut ctx = context();
            ctx.seed_derivation.method = method_stride.0;
            ctx.seed_derivation.stride = method_stride.1;
            let locked = lock_hypothesis_bound(hypothesis(), ctx.clone()).unwrap();
            let seeds = locked.confirmation_seeds();
            assert_eq!(seeds.len(), 20);
            let unique: std::collections::BTreeSet<_> = seeds.iter().collect();
            assert_eq!(unique.len(), 20, "derived seeds distinct");
            for s in &seeds {
                assert!(*s >= CONFIRMATION_SEED_BASE && *s < CONFIRMATION_SEED_LIMIT);
            }
            // Hypothesis mutation under identical context: rejected.
            let mut mutated = hypothesis();
            mutated.threshold_bp = 1000;
            assert!(matches!(
                locked.confirm(&mutated, &ctx, &bound_trials(&locked, 20)),
                Err(BoundLockError::Hypothesis(
                    ConfirmError::FingerprintMismatch { .. }
                ))
            ));
            // Discovery-seed reuse and budget violation stay loud.
            let mut t = bound_trials(&locked, 20);
            t[0].seed = 1000;
            assert_eq!(
                locked.confirm(&hypothesis(), &ctx, &t),
                Err(BoundLockError::Hypothesis(
                    ConfirmError::DiscoverySeedReuse { seed: 1000 }
                ))
            );
            let short = bound_trials(&locked, 20)[..19].to_vec();
            assert_eq!(
                locked.confirm(&hypothesis(), &ctx, &short),
                Err(BoundLockError::Hypothesis(ConfirmError::BudgetViolation {
                    expected: 20,
                    presented: 19
                }))
            );
            // Killed verdict still reachable on the bound path.
            assert_eq!(
                locked
                    .confirm(&hypothesis(), &ctx, &bound_trials(&locked, 15))
                    .unwrap()
                    .verdict,
                Verdict::Killed
            );
        }
    }
}
