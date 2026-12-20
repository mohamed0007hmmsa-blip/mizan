# Witness family adversarial audit (2026-12-20, local, not uploaded)

Scope: `rust/crates/engine-complexity/src/syndrome_witness.rs`,
`unified_witness.rs`, `dual_witness.rs`, `pcas_lc.rs` only.
No model/provider calls, no upload.

## Reproduction before fixing

A temporary probe (56 checks, removed after) reproduced **54/56
as coded**; the other 2 were confirmed on recheck in corrected
form (greedy on a ragged matrix silently returned `[0,1]`
instead of panicking; `compare_previous(1, 2)` ran with
`puncture_attempted = 0`). Valid-input fingerprint captured
before fixing: FNV-1a `0415896347e4dbae`, 2824 bytes over
syndrome generate/verify/attack/puncture JSON, dual score,
hybrid score, ladder comparison, deviation comparison/
consistency/guidance, and a PCAS confirmation.

- Syndrome JSON/API (20): wrong-type `n`/`q`/`seed`/`mode`
  silently defaulted (fractional `q:12.9`, negative seed),
  `include_witness:"false"` and `include_witness:0` both leaked
  the witness, `headline:true` accepted, duplicate keys
  last-wins (including `headline:true` then `false` and a
  second `mode`), float seed `9007199254740993.0` silently
  became `...992`, float seed `1.8446744073709552e19` saturated
  to `u64::MAX`, `n:1e999` defaulted, decode with both
  `candidate` and an inconsistent `syndrome` silently used the
  candidate, `puzzle` plus `seed` silently used the puzzle,
  forged `headline`/`unique` keys inside a puzzle object
  accepted, `vandermonde_checks` accepted `r = 100_000`
  (unbounded allocation) and an empty vector (zero checks as
  empty evidence), non-generate outputs carry no
  `headline:false`, r=0 ambiguity weights are (0,1) and r=0
  decode returns the zero error.
- Dual/deviation (25): `from_parts` accepted negative reduced
  costs (wrong answers could earn negative regret) and a
  nonzero witness cell; `coupled_score` of zero layers returned
  0; empty family and negative pattern components accepted;
  zero deviation with nonzero pattern accepted;
  `relative_score` overflowed at scale = deviation = i64::MAX;
  `pattern_distance` overflowed; zero pattern charge reported
  similarity 1.0 while deviations differed 0 vs 100; profiles
  from different families compared as the same tests; a forged
  profile (negative deviation, scale 0) was accepted;
  consistency mean pattern distance 0.0 on zero pairs (single
  profile, and all-different families); `generation_guidance`
  on an empty history returned Escalate; Hungarian overflowed
  on i64::MIN/MAX costs and accepted n = 600; greedy silently
  answered a ragged matrix; pair-swap "improved" a duplicate
  start; `witness_unique_under_noise(-1)` panicked; a
  struct-literal forged witness panicked in
  `verify_certificate` and `score`; `witness_cost` and
  `margin_lower_bound` overflowed; consistency total and
  guidance charges overflowed.
- Unified (6): `from_dual` accepted a prime above i64::MAX,
  after which the signed-residue cast wrapped and the free
  zeroth moment was nonzero for a permutation answer;
  struct-literal `r = 0` made the syndrome reading vacuous and
  the hybrid verdict false-accepted a punctured alternative;
  `compare_previous(0, 7)` returned all-zero counts as a ladder
  result; `compare_previous(1, 2)` ran with zero puncture
  attempts; `from_dual` accepted a forged dual with mismatched
  shapes.
- PCAS-LC (5): threshold 0 bp AtLeast confirmed with the
  pattern absent in every trial; 10_000 bp AtMost confirmed
  with it present in every trial; a presented hypothesis with
  duplicate discovery seeds fingerprinted identically to the
  lock (the encoding dedups) and confirmed;
  `confirmation_seed(2^32) == confirmation_seed(0)`; empty
  discovery-seed set lockable.

## Fixes (tightening only, 48 of 56)

Syndrome (17): present-but-invalid JSON fields are loud errors
(wrong type, negative, fractional, float above 2^53-1 where
float64 stops naming exact integers, non-boolean
`include_witness`, non-string `mode`); duplicate keys anywhere
and forged `headline`/`unique_ideal_proven` non-false values at
any nesting are rejected; `puzzle`+seed fields and
`candidate`+`syndrome` together are ambiguous-input errors;
`vandermonde_checks` caps `r` at MAX_R and rejects an empty
vector. Absent fields keep their documented defaults.

Dual (22): `from_parts` rejects negative reduced costs and
non-tight witness cells (zero off-witness puncture cells stay
legal, certificate still reports non-unique); a shared
`validate_structure` guards score/answer_cost/puncture/margin/
optima/noise against struct-literal forgery (errors or
None/false/0, never panics); witness cost, margin bound, cycle
regret, pattern distance and guidance charges use i128 with
clamping; Hungarian potentials are i128 and n is capped at
MAX_N; greedy returns empty on ragged input; pair-swap returns
the start unchanged on non-permutation/ragged input;
`coupled_score` rejects zero layers; profiles reject empty
family and negative pattern components, and forged profiles
are re-validated in compare/consistency/guidance;
`relative_score` never returns NaN or > 1 on forged input;
zero pattern charge reports similarity 1.0 only when
deviations actually agree, else 0.0; family-mismatched
comparisons are rejected; consistency total overflow is an
error; empty/invalid guidance history returns
ConfirmFreshSeeds, never Escalate; negative noise epsilon
returns None.

Unified (6): one `validate` (r in 1..=64, structurally valid
dual, prime q with 2n < q <= i64::MAX) runs in `from_dual`,
`score`, `full_syndrome`, `decode_from_syndrome` and
`puncture_cycle`, so a forged r=0 hybrid errors instead of
false-accepting; `compare_previous` requires 1..=100 instances
and n in 3..=8 (exhaustive permutations, at least one puncture
attempt).

PCAS (3): degenerate thresholds (0 bp AtLeast, 10_000 bp
AtMost) are rejected at lock; the presented hypothesis is
validated after the fingerprint check, closing the
duplicate-discovery-seed dedup bypass; discovery-seed reuse
check uses a set instead of a linear scan per trial
(budget x seeds was quadratic).

## Not fixed, by design or kept for byte-identity (8 of 56)

- Non-generate syndrome JSON modes still carry no
  `headline:false` field: adding it would break byte-identical
  valid output; generate mode already hardcodes it and forged
  headline input is now rejected everywhere.
- r=0 ambiguity weights (0,1) and r=0 zero-error decode are
  the documented, test-pinned edge semantics (radius 0).
- Zero deviation with a nonzero pattern is legitimate
  puncture evidence (regret 0, moved > 0); an attempted fix
  broke unified puncture scoring and was reverted.
- Consistency mean pattern distance stays 0.0 with zero
  same-family pairs: existing multi-family callers read
  `total_deviation` from the same report, and the type has no
  null; `tests` names the denominator.
- `confirmation_seed` counters alias modulo 2^32 by
  pigeonhole (seeds live in a 2^32 range); confirmation only
  accepts counters below the locked budget.
- Empty discovery-seed set stays lockable: a hypothesis
  declared before any discovery is still confirmed only on
  fresh derived seeds.

## Valid-input fingerprint (before vs after)

The pinned fingerprint test replays the pre-fix capture:
**byte-identical**, `0415896347e4dbae`, 2824 bytes. Scores on
genuinely valid inputs are unchanged; numbers change only
where they were previously produced from empty, forged or
corrupt evidence (zero-layer coupled score, empty-history
escalation, zero-charge similarity with differing deviations,
degenerate PCAS thresholds, vacuous r=0 hybrid verdicts).
Any stored result relying on those paths is not comparable
and should be re-run. New rejections are loud errors, not
silent repairs.

## Verification

- `cargo test -p engine-complexity`: 180 + 7 + 4 passed,
  0 failed (172 + 7 + 4 before; 8 new audit regression tests:
  2 syndrome, 3 dual, 1 unified, 2 PCAS including the pinned
  fingerprint).
- `rustfmt` on the four owned files.
- `cargo clippy -p engine-complexity --all-targets`: 4
  warnings, all pre-existing outside the owned files (3 doc
  list in `error_patterns.rs`, 1 clone-to-slice in
  `diversity.rs`); none in the owned files. (Two clippy
  attempts during the audit were blocked by concurrent edits
  breaking `engine-text`/`engine-rules`; the final run above
  completed.)

## Limits

- Public struct fields still allow building forged instances;
  every scoring entry point now validates, but infallible
  accessors (`floor`, `witness_cost`, `decoding_radius`)
  clamp/return 0 on forged input rather than erroring.
- `permutations(n)` remains uncapped for direct callers
  (documented caller-caps); internal callers cap at
  MAX_BRUTE_N / n <= 8.
- PCAS fingerprint is still a non-cryptographic in-module
  hash; collision search and re-locking remain outside the
  layer, as documented in the module.
- Syndrome JSON defaults for absent fields (seed 1, n 12,
  q 101, r 6, witness included) are kept for compatibility;
  only present-but-invalid values became errors.
