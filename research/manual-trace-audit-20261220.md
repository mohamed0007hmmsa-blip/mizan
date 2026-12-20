# Manual tests + thinking trace adversarial audit (2026-12-20, local, not uploaded)

Scope: `rust/crates/engine-complexity/src/manual_tests.rs` and
`thinking_trace.rs` only. No model/provider calls, no upload.

## Reproduction before fixing

A temporary probe (56 checks, removed after) reproduced **56/56 defects**:

- Manual (24): `pass_fraction:0` accepted, empty answer passed, wrong
  answer passed, all-missing suite earned band + `mapped_score:100`,
  punctuation-only ideal normalized to empty and a punctuation answer
  earned full points, empty answer earned rubric points via an
  empty-normalizing term, `mapped_score:1e999` accepted, two
  `max_points:1e308` items summed to inf (perfect fraction != 1, JSON
  contained `inf`), duplicate `headline:true` then `false` accepted,
  `headline:"true"` accepted, top-level `headline:true` accepted,
  duplicate model names compared a model to itself, duplicate answer
  keys silently overwritten, hand-forged report emitted `NaN`/`inf`
  into JSON, `band_for(inf)` returned the top band, string
  `points`/`max_points` silently defaulted, negative `level` clamped
  to 0, non-string rubric terms filtered (making criteria easier),
  both-models-all-missing reported 100% error-pattern similarity,
  `unique_ideal_proven:true` accepted, possible answer declaring both
  `fraction` and `points` silently preferred one.
- Trace/space (32): unchecked empty step counted as correct, NaN /
  negative effort accepted, duplicate premises accepted, cycles and
  self-dependency misnamed `missing_premise`, empty-vs-empty diff
  reported premise-edge agreement 1.0, no-dependency diff also 1.0,
  token/effort ratios with zero denominator reported 0.0, five
  `check_no_ideal` empty-evidence passes (missing term/value/bounds,
  negative `min_words`, empty reference with `min_overlap:0`),
  `prove_unique_nogood` with budget 0 claimed `satisfiable:false`
  while `exhausted:false`, duplicate domain values produced duplicate
  solutions, parity value 2 accepted, `AllDifferent` with a duplicated
  variable accepted as unsatisfiable, negative/fractional tokens,
  infinite effort, non-string premises filtered, string `claimed`
  ignored, duplicate model names, three traces silently compared the
  first two, space outputs carried no `headline:false`,
  `headline:true` input accepted, `total_tokens` below effective-path
  tokens accepted, negative `min_support`, fractional `variables`
  truncated, no-aligned-steps mean similarity 0.0 with denominator 0.
- Code-inspected additionally: token-sum `u64` overflow (panic in
  debug / wrap in release), `Constraint::holds`/`propagate`
  out-of-range index panics, `Diff`/`SumEq` `i64` overflow.

## Fixes (tightening only)

Manual: `pass_fraction` must be in (0,1]; passing requires a non-empty
answer and points > 0; no evidence at all earns no band/mapped score
(attempted-but-zero keeps the user's baseline band); ideal/possible/
rubric targets that normalize to empty are rejected, and matching
guards empty targets/terms; `mapped_score` must be finite, band labels
non-empty, suite max-points sum finite; `band_for` non-finite -> none;
forged-flag scan rejects any `headline`/`unique_ideal_proven` key with
a non-false value (duplicate keys included) at input, suite, item,
possible, rubric and band level; duplicate answer keys and duplicate /
empty model names rejected; both-models-all-missing comparison is
`no_data:true` with `suite_items` named, `compared_tasks:0`,
similarity `null`; present-but-wrong-type fields are loud errors
(no silent defaults); `level` must be a non-negative integer; possible
answers declare `fraction` XOR `points`; report JSON prints
non-finite/out-of-range numbers as `null`, never `NaN`/`inf`.
`headline:false` remains hardcoded in every manual output.

Trace: effort/`total_effort`/`claimed` finite and >= 0; duplicate or
empty premises rejected; premise cycles (incl. self-dependency) get a
new `StepStatus::Cycle` / `"cycle"` kind, forward references stay
`missing_premise`; token sums are checked (overflow is an error),
`total_tokens` below effective-path tokens rejected; `correct_steps`
counts only executable-checked `Ok` steps, new `unchecked_steps`
field names the rest, tokens-per-correct-step is null with zero
correct steps; diff mean similarity and premise-edge agreement are
`null` on zero denominators (empty-vs-empty included) with
`premise_edge_match`/`premise_edge_total` named; token/effort ratios
are `null` on zero denominator with both totals named; temporal
patterns name `temporal_sequences` and `temporal_min_support`;
`check_no_ideal` requires its fields, finite ordered bounds,
`min_overlap` in (0,1], non-empty reference tokens, single-token
contains terms, synonym-mapped term lookup; space validation rejects
duplicate domain values, parity outside {0,1}, empty/duplicated
constraint variables; `holds`/`propagate` are out-of-range-safe and
use `i128` for diff/sum; incomplete no-solution search reports
`satisfiable:null`; all space outputs carry `headline:false`; strict
parsing for counts (no truncation/saturation/sign flips), strings,
premises, model names (max two traces), `error_sequences`,
`min_support`, domain/constraint integers; forged-flag scan on trace
and space inputs.

Two-model error-pattern comparison itself (in `error_patterns.rs`,
not owned here) was already magnitude-aware Bray-Curtis with cosine
diagnostic-only at zero weight; this round only stopped the
empty-vs-empty 100% case at the manual entry point and named
denominators in trace comparison.

## Valid-input fingerprint (before vs after)

Representative valid outputs captured before the fixes and re-run
after: manual single report, manual two-model comparison and
`check_no_ideal` are **byte-identical**. Trace two-model, trace diff
and the three space modes differ only by additive fields
(`unchecked_steps`, `premise_edge_match/total`, ratio denominators,
`temporal_sequences/min_support`, `headline:false`).

## Comparability impact

Scores on genuinely valid inputs are unchanged. Numbers change only
where they were previously produced from empty/invalid evidence:
unchecked steps no longer inflate `correct_steps`, empty comparisons
report no-data instead of 0/1.0/100%, and incoherent suites/traces are
rejected loudly instead of silently repaired. Any stored manual/trace
result that relied on those paths is not comparable to new output and
should be re-run.

## Verification

- `cargo test -p engine-complexity`: 172 + 7 + 4 passed, 0 failed
  (12 new audit regression tests: 6 manual, 6 trace).
- `rustfmt` on both owned files (both were fmt-clean before).
- `cargo clippy -p engine-complexity --all-targets`: 4 warnings, all
  pre-existing in `error_patterns.rs` (3 doc-list) and `diversity.rs`
  (1 clone-to-slice); none in the owned files.

## Limits

- A user can still declare a baseline band at `min_fraction:0` with a
  mapped score; it now requires at least one non-empty answer, but
  user criteria remain user criteria (labelled, never headline).
- `mapped_score` may be any finite value (user scale); only
  non-finite values are rejected.
- Cycle detection is O(steps x edges); fine for declared traces, not
  a streaming guarantee.
- `StepStatus::Cycle` is a new enum variant: downstream exhaustive
  matches (none in this repo) must add an arm.
