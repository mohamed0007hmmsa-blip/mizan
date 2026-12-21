# Distort seed/certificate refusal gap — 2026-12-21

Local iteration only: no publish/push, no model/provider calls.
Historical task/run files are not modified (distort ladder task
file sha256 `9eac93c1...` before and after).

## Fairness finding first (affects historical scores)

The refusal was not a TASK/SEED bookkeeping leak and not a
non-unique ideal. It was a worked-example collision, and there
were two leaked historical tasks, not one:

- `L1-93100` (insert/en, seed 93100 % 1638 = entry 1372,
  comparison "Which larger 31 or 13"): the prompt's primary
  insertion example quoted exactly that clean question, its
  distorted form "Which liarger 31 oir 13", and the answer
  "31" written "3i1". The current certificate gate refused it
  (`prompt contains engine-private metadata "plain_question"`,
  17 non-whitespace chars, above the gate's 16-char threshold).
- `L2-93200` (substitute/en, entry 1472, half "What half 14"):
  the primary substitution example quoted exactly that clean
  question, its distorted form "What talf 14", and the answer
  "7" written "7t". At 10 non-whitespace chars it was below
  the gate threshold, so it issued and scored normally.

Both models answered both tasks with exactly the example
answer (3i1, 7t), verdict 1 recorded and current. Historical
distort-ladder totals therefore include 2/30 leaked tasks:
recorded Muse 29/30 and DeepSeek 23/30 become 27/28 and
21/28 with the leaked pair excluded; current rescoring
28/30 and 24/30 becomes 26/28 and 22/28. The Sol waves have
no example collision (0/24 distort tasks, wave1+wave2).
Historical files are labelled here, not rewritten; the
independent-reproduction harness now regenerates `L1-93100`
(no longer unscorable), so its counts moved (below) — the
leak exclusion above is an analysis label, not a rescore.

## Reproduction (before fix, from files/binary)

- Ladder specs (30): 29 accepted, 1 refused —
  `L1-93100`, certificate refusal, `plain_question` class.
- Full pool cycle, seeds 0..1637 (dataset = 1,638 entries):
  insert/en 1,539 accepted / 98 ineligible / 1 certificate
  refusal (seed 1372); substitute/en 1,540 / 98 / 0 (seed
  1472 accepted but leaking, above); chain-insert/mixed
  1,540 / 98 / 0. The 98 ineligible seeds are the contiguous
  multiplication block 234..331: those entries ("Compute
  6 * 3" shape) have one eligible word, and distortion needs
  at least two. That is a generator error, not a certificate
  refusal and not non-uniqueness: every issued task's ideal
  is certificate-verified (registry gate, `verify_certificate`
  re-checks structure + regeneration).

## Root cause and fix (right layer each)

1. Generator bug (example collision): `worked_example()` in
   `crates/engine-extensions/src/distort.rs` now chooses
   between the primary example and a non-dataset alternate
   (insertion: "Which ocean is larger Pacific or Atlantic";
   substitution: "What color is ripe banana"). The primary
   stays byte-identical for every non-colliding task (fixed
   ruler / regeneration: Sol wave prompts still regenerate
   216/216 identical); the alternate is used exactly when
   the example would contain the task's plain or distorted
   question, or the question contains the example's clean /
   distorted form (whitespace-insensitive, any length — the
   16-char gate threshold no longer matters). A custom
   question colliding with both refuses loudly
   ("worked example would leak..."). The admission gate is
   not weakened; uniqueness handling is untouched.
2. Expected refusals (ineligible entries): deterministic
   seed-selection policy `advance-1000-recorded-v1` in
   `runs/distort_ladder_20261218.py`, same shape in the Sol
   all-branches writer (whose previous +1000 reseed was
   silent). Known classes only — `ineligible-entry`,
   `certificate-refusal`, `example-leak-refusal` — advance
   by a fixed +1000 step with mode/languages/level unchanged,
   max 100 attempts, and every skip is recorded in the task
   file as `seed_selection` {policy, requested_seed,
   skipped: [{seed, refusal_class, reason}]} (engine-private,
   asserted absent from prompts). Unknown errors fail
   closed. Filtering the pool to eligible entries was
   rejected: it would change the seed->entry mapping for
   every seed and break regeneration of saved batteries.
   Rule recorded in `runs/README.md`.

## Verification (exact counts)

- Fresh distort ladder built to scratch twice: 30/30 built,
  0 skips, 0 TASK/SEED leaks, byte-identical both times
  (sha256 `56401e6b...`); alternate example in exactly the
  2 formerly leaked tasks, primary in 28/30; prompts vs
  2026-12-18 identical 0/30 (known wording change),
  distorted-question line identical 24/30 (6 parity-note
  wording differences predating this round).
- Post-fix pool sweep via binary, seeds 0..1637:
  insert/en, substitute/en, chain-insert/mixed each
  1,540 accepted / 98 ineligible / 0 certificate refusals /
  0 accepted prompts containing the plain question.
- Policy against the real binary: requested 234 -> 1234
  (1 recorded ineligible skip), 331 -> 1331 (1 skip);
  1372 and 1472 now issue at the requested seed, 0 skips.
- Independent reproduction harness, exit 0, output sha256
  `fcb29187...`: regenerated 394/406 (was 393), refused 0
  (was 1), semantic non-regenerable 12, ideal-not-saved 286,
  prompt identical 243/394 checked, unexplained 0, tamper
  11/11. Distort rescoring n=30 both models (above).

## Refutations — attacks on the fix

1. Adversarial custom questions: colliding with the
   alternate example falls back to the primary with no leak;
   containing both example questions refuses loudly
   (Rust test). A plain question that is a substring of the
   fixed rule text (not the example) is still refused by
   the admission gate and recorded as `certificate-refusal`
   by the policy — not silently issued.
2. Full-pool sweep test: all 1,638 entries x ar/en/de
   renderings, insertion and substitution examples — 0
   leaks at any length, exactly 98 ineligible per language;
   mixed-language seeds 200..399 through `generate()`:
   102 issued / 98 refused, 0 leaks. (Mixed renderings mix
   >=2 languages among word slots, so they cannot equal an
   all-English example; the generator check covers them
   regardless.)
3. Policy attacks (Python tests, 5/5): unknown error is
   never reseeded past; exhaustion after 100 attempts is
   loud; same inputs give identical records; skipped seeds
   carry class + reason, requested seed is preserved.
4. Difficulty-bias attack: skipping is not neutral.
   Multiplication entries (98/1638 = 5.98% of the pool)
   never enter the distort branch at all. Over all 1,638
   requested seeds the +1000 step maps the multiplication
   block into the sequence block, so final form shares are
   sequence 258/1638 = 15.75% vs 160/1540 = 10.39% of the
   eligible pool, every other form diluted proportionally
   (word 35.16% vs 37.40%, translation 17.58% vs 18.70%,
   arithmetic-add/sub 14.29% vs 15.19%, comparison 5.31%
   vs 5.65%, parity/double/half 11.90% vs 12.66%).
   Reseeded tasks are longer sequence questions, not
   cherry-picked easier ones, but the form mix is biased
   and now disclosed. In the actual ladder (30 seeds) and
   Sol waves (24 distort seeds) the policy triggered 0
   times, so no measured battery carries this bias yet.
   Limit: no model-difficulty data exists for refused
   seeds (never issued), so bias is measured on form mix
   only, not on scores.
5. Determinism: fresh ladder byte-identical twice (above);
   example choice is a pure function of mode + plain +
   distorted question; seed policy is a pure function of
   requested seed + refusal classes.

## Gates

- `cargo test -p engine-extensions distort` — 12/12
  (2 new), exit 0.
- `cargo test --workspace` — 673 passed / 0 failed /
  1 ignored, exit 0. `cargo fmt --check` exit 0;
  `cargo clippy -p engine-extensions --all-targets` exit 0;
  `cargo build --release` exit 0.
- `python3 runs/test_distort_ladder_seed_policy.py` — 5/5,
  exit 0. `python3 runs/test_sol_all_branches_runner.py` —
  4/4, exit 0. `python3 tools/test_independent_reproduction.py`
  — 16/16, exit 0.
- `python3 tools/check_organization.py` — exit 0, ratchet
  OK (53 Lean / 2,650 theorems; 78 Rust files / 108,735
  lines). Disclosed: `distort.rs` grew 1,373 -> 1,589
  lines, crossing the 1,500 large-file line (24 such files);
  splitting it is move-only work for a later round, not
  done silently here.
- No Lean file touched.

## Limits / next publish

- The 16-char metadata threshold in the admission gate is
  unchanged: a short plain question quoted by some future
  prompt text other than the worked example could still
  pass the gate. The generator-side example check has no
  threshold, but the gate itself was not tightened this
  round (tightening it needs its own false-refusal sweep
  across families).
- Noise/mixed families have no worked example (grep-verified
  distort-only), so no sibling fix was needed; their seed
  handling is unchanged (no known refusal class).
- Historical leaked pair stays in the historical files and
  totals; any future reporting of the 2026-12-18 distort
  ladder should use the 28-task exclusion above or label
  the 2 leaked tasks.
- `research/publish-evidence-20261221.json` is staler after
  this round (distort.rs, two writers, new test, README,
  this note; Rust test count 671 -> 673). Next publish must
  refresh the evidence packet covering this round,
  chained-reseal, claims audit on a quiet tree, live
  approval, file-by-file readback. No publish attempted.
