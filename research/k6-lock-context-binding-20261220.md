# K6 lock context binding — 2026-12-20

Local only. No upload, no model/provider calls. Edited exactly one
existing file, `crates/engine-complexity/src/pcas_lc.rs`, plus this
report. No caller files edited.

## 1. Gap being closed (from the K6d audit)

`k6d-seed-grinding-audit-20261220.md` §2: the PCAS-LC lock bound only
pattern description, threshold, direction, budget, and declared
discovery seeds. It bound no generator/engine version, no task
family or family mix, no size/difficulty parameters, and no
seed-derivation version/method/inputs, so the same hypothesis locked
and confirmed identically under any generation context — e.g. a
descriptor saying "n>=16" confirmed on tasks of any family or size,
and family composition was grindable (symmetry share 0.20–0.85 vs
median 0.50 over 200 candidate locks).

## 2. What was implemented

A versioned, context-bound lock (v2) in `pcas_lc.rs`, additive to the
existing API; the old path is retained and explicitly labeled
**legacy/unbound** in its docs, with `is_context_bound() == false`.
The bound path is documented as the recommended path.

- `LockContext` (`context_version = LOCK_CONTEXT_VERSION = 2`) binds:
  - `engine_version` (string),
  - `generator_version` (string) and `generator_build_id` (string),
  - `family_mix`: `FamilyShare { family, weight_bp }` entries,
    weights in `1..=10_000` bp summing to exactly 10_000,
  - `size_difficulty`: `width`, `height`, `difficulty_level`
    (each ≥ 1) plus named `extra_params` key/value pairs,
  - `seed_derivation`: `version` (`SEED_DERIVATION_VERSION = 1`),
    `method` (`Consecutive` or `Strided`), `domain`,
    `counter_start`, and odd `stride` (1 iff consecutive).
- Canonical encoding: fixed field order, length-prefixed strings,
  family mix sorted by family name, extra params sorted by key
  (presentation order is not context). The bound fingerprint is
  FNV-1a + SplitMix64 avalanche over
  `"PCAS-LC-v2-bound" || hypothesis fields || context fields`;
  `LockContext::context_fingerprint()` hashes the context alone
  under `"PCAS-LC-context-v2"`. Legacy v1 encoding and fingerprint
  are byte-identical to before (the pinned audit fingerprint test
  still passes unchanged).
- `lock_hypothesis_bound(hypothesis, context)` validates both,
  including that the declared counter range fits `u32` for the
  locked budget. Confirmation seeds are derived by the locked
  derivation rule from the bound fingerprint, staying in
  `[2^32, 2^33)` and distinct within the budget (odd stride is
  injective mod `2^32`).
- `confirm_bound(locked, presented, presented_context, trials)`
  checks, in order: presented context well-formed (malformed is
  rejected, never scored); presented context identical to the
  locked context (any substitution is a loud
  `BoundLockError::ContextMismatch`, never silently scored); bound
  fingerprint match; presented declaration valid; then the shared
  trial protocol (discovery-seed reuse, exact budget, exact derived
  seed set) and exact threshold evaluation.
- Errors are a new `BoundLockError` wrapping the existing
  `ConfirmError`, so no existing exhaustive match on `ConfirmError`
  breaks. No in-repo caller of the lock API exists outside
  `pcas_lc.rs` (grep: only a mirrored copy in the K6d adversarial
  test and module listings), so no caller migration was needed or
  made. Caller migration note for future/external callers: switch
  `lock_hypothesis`/`confirm` to
  `lock_hypothesis_bound`/`confirm_bound` and declare the real
  generation context; the K6d mirror test still mirrors the legacy
  v1 fingerprint, which is unchanged.

## 3. Adversarial tests (written first, then implemented)

Tests were added before the implementation and failed to compile
(70 errors: the bound API did not exist), reproducing that the old
protocol had no context to bind or check. Baseline before the
change: 10/10 `pcas_lc` tests passed. After: 13/13 `pcas_lc` tests
pass (10 pre-existing + 3 new), including:

- **12/12 context substitutions** of the same hypothesis — engine
  version, generator version, generator build id, family-mix
  weights (50/50 → 85/15), family name, width, height, difficulty
  level, extra parameter value, seed-derivation domain, counter
  start, and method+stride: under the legacy lock each left the
  fingerprint identical (12/12 invisible); under the bound lock each
  changed the bound fingerprint and the context fingerprint and was
  rejected at confirm as `ContextMismatch` (12/12).
- **2/2 version substitutions** (context version, seed-derivation
  version) rejected at both lock and confirm.
- Identical context still confirms (16/20 at an 80% threshold);
  reordered family mix / extra params (same canonical context)
  still confirm; bound fingerprint differs from the legacy
  fingerprint for the same hypothesis and is deterministic.
- **20/20 malformed contexts** rejected at both lock and confirm:
  empty/whitespace engine, generator, and build strings; control
  character; over-long string (>256 bytes); empty family mix;
  weights not summing to 10_000; zero weight; duplicate family;
  empty family; zero width/height/difficulty; duplicate extra key;
  empty extra key/value; empty seed domain; even stride;
  consecutive method with stride ≠ 1; counter range overflowing
  `u32` for the budget.
- Protocol checks preserved on the bound path for both derivation
  methods: seeds disjoint from the discovery range and distinct,
  hypothesis mutation rejected, discovery-seed reuse rejected,
  budget violation rejected, killed verdict still reachable.

Full package run: `cargo test -p engine-complexity` — **223 passed,
0 failed, 0 ignored** (207 library tests, including the 13 `pcas_lc`
tests; 10 diversity adversarial; 6 shortcut-gate adversarial;
0 doc-tests).

## 4. Honest limits (what this does not fix)

- **Pre-lock grinding is not prevented.** Without public randomness
  drawn after commitment, external pre-registration, or a
  prior-lock registry, an operator can still search candidate
  hypotheses *and candidate contexts* offline and lock only the
  best-looking combination; nothing here detects that search. The
  K6d-literal kill therefore stands; this change removes one
  substitution dimension, it does not resurrect a
  grinding-resistant "locked confirmation" claim.
- Binding proves confirmation was scored against the context
  declared at lock time; it does not prove the declared strings
  truthfully describe the generator that actually produced the
  tasks. That needs the generator itself to emit/check the context
  (caller-side, not done here) or an external record.
- The fingerprint is a deterministic in-module hash, not a
  cryptographic commitment; collision search and re-locking a
  different context as "the original" remain outside this layer
  without an external timestamped record of the fingerprint.
- Context binding does not prove a weakness, measure a model, or
  change any score. No model/provider calls were made; nothing was
  uploaded.

## 5. What binding does fix

Post-lock context substitution: after a bound lock exists, running
confirmation under a different engine/generator build, family mix,
size/difficulty, or seed-derivation rule than declared — while
presenting it as the locked confirmation — is now mechanically
rejected instead of silently scored, and each such substitution
produces a different commitment fingerprint that an external record
can distinguish.
