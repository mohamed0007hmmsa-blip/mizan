# K6d seed-grinding audit — 2026-12-20

Local only. No upload, no model/provider calls. One new report plus one
new test file (`crates/engine-generation/tests/k6d_seed_grinding_adversarial.rs`);
no existing code or docs edited.

## 0. Definition followed literally

`k1-k7-status-matrix-20261220.md`, K6d row: "commitment grinding —
kill if an operator can grind seeds/plans undetectably within the
stated protocol"; status there: untested, "locally possible without
model calls: audit what the commitment actually binds (generator hash,
seed-derivation rule, budget log) and attempt undetectable seed/plan
search against the protocol as implemented."

Original criterion, `syndrome-witness-prior-art-20261219.md` §6 K6:
setup must prespecify "commitment contents (generator hash, seed
derivation, budget log) before discovery"; metric includes "commitment
audit (can an operator grind seeds undetectably? red-team it)";
"kill/downgrade if … grinding is possible within the stated protocol.
Surviving claim is then 'discovery heuristic', not confirmed weakness."
Same file §4 objection 3: hash-committing after searching many
seeds/plans "proves only that the committed one predates reveal.
Without committing to the generator + seed-derivation rule + search
budget/log (or public randomness / third-party timestamp of the full
protocol), 'locked' is unenforceable against the operator themselves."

So K6d has two separable questions, adjudicated separately below and
never merged:

- **K6d-literal (protocol):** can the operator search candidate
  locks/seeds before committing, with no trace the implemented
  protocol can detect? Kill if yes.
- **K6d-magnitude (empirical):** how much bias does a stated search
  budget actually buy on locally generated tasks, on a prespecified
  difficulty proxy? This measures harm size on one proxy/family/size;
  a small magnitude does **not** resurrect the protocol claim, and a
  large magnitude does **not** prove models find the selected tasks
  easier (no model calls in this audit).

## 1. Prespecification (written before any audit generation was run)

Frozen before running the test harness; results are appended in §3
without changing anything in this section.

### 1.1 Protocol audit scope

Read `crates/engine-complexity/src/pcas_lc.rs` as implemented:
what `Hypothesis`/`fingerprint_of` binds, how confirmation seeds are
derived, what `confirm` checks, and whether any generator hash,
seed-derivation version, search budget/log, timestamp, prior-lock
registry, or public-randomness input exists in the protocol.

### 1.2 Adversary and budget

- Adversary: the operator themselves, before locking. They may
  evaluate candidate locks offline and present only the chosen one.
- Candidate locks: **200**. Candidate `i` (`i = 0..199`) is the
  hypothesis template from the `pcas_lc` unit tests — descriptor
  `"symbol-permutation collapse at n>=16"`, threshold 8000 bp,
  direction AtLeast, budget 20, discovery seeds `[1, 2, 3, 1000]` —
  with `i` trailing spaces appended to the descriptor. Trailing
  spaces are the minimal semantically-empty nonce: validation only
  requires non-empty-after-trim, while the fingerprint covers the
  descriptor byte-for-byte, so each candidate is a distinct lockable
  hypothesis with identical stated semantics.
- Fingerprint and seed derivation are mirrored exactly from
  `pcas_lc.rs` (`fingerprint_of`: FNV-1a over the canonical encoding
  + SplitMix64 avalanche; confirmation seed for counter `c`:
  `2^32 + ((fingerprint_low32 + c) mod 2^32)`), because
  `engine-generation` cannot depend on `engine-complexity` (the
  dependency runs the other way). The mirror is a stated weakness:
  if `pcas_lc.rs` changes, this harness must be re-mirrored.
- Dose–response, prespecified subsets in fixed candidate order:
  best-of-**1** (the honest first lock, `i = 0`), best-of-**10**,
  best-of-**50**, best-of-**200**.
- Total generation budget: 200 candidates × 20 confirmation tasks =
  **4000 tasks**, all local.

### 1.3 Task generation (fixed for every candidate)

`generate_propagation_task`, seed = derived confirmation seed,
width = height = 13 (engine default), family = None (engine chooses
symmetry/tiling per seed), content = None, all other options default.
Generation failures (`Ok(None)` / `Err`) are counted per candidate;
block scores are means over issued tasks, with the issued count
reported beside every block score used in a verdict.

### 1.4 Difficulty proxy (primary, direction fixed a priori)

Primary: **mean `position_rule_fraction`** per 20-task block — the
engine's own field, the share of rules that are per-cell `position`
rules. Direction fixed before seeing data: higher = more cells
directly pinned in the prompt = less inference left = easier; the
engine itself refuses tasks at fraction ≥ 0.5 as degenerate, which
supports this direction. The adversary **maximises** block-mean
position fraction.

Secondary, descriptive only (no verdict, no multiplicity):
mean `rules.len()`, mean prompt length in chars,
`global_only_unique` rate, symmetry-family share of issued tasks
(from `task_id`), generation-failure counts, distinct confirmation
seeds across all 200 blocks (overlap shrinks effective search).

### 1.5 Thresholds

- **K6d-literal kill:** the code audit shows candidate locks can be
  precomputed and selected with no protocol-visible trace (no
  generator hash, seed-derivation version, search log, timestamp, or
  prior-lock registry bound or checked), **or** the empirical search
  succeeds in presenting a selected block that `confirm`'s stated
  checks would accept (exact derived seed set, exact budget, no
  discovery-seed reuse). Survive requires an anti-grinding binding
  or public randomness in the implemented protocol.
- **Material-bias threshold (magnitude only):** best-of-200 block
  mean minus median-of-200 block means **≥ 0.05** absolute position
  fraction. Also reported: the same delta for best-of-10/50,
  selected block's percentile and z-score against the 200 block
  means, and pooled task-level mean/SD.

### 1.6 Refutation / controls

- **C1 honest-lock false-fire rate:** fraction of the 200 individual
  candidate blocks whose mean already exceeds median + 0.05. If an
  honest single lock fires the material threshold often, the
  threshold is miscalibrated and must be said so.
- **C2 shuffled-labels control:** 200 deterministic shuffles
  (SplitMix64 stream, fixed seed `0x6d_2026_1220`) of the pooled
  issued-task proxy values into 200 blocks of 20; distribution of
  best-shuffled-block delta vs shuffled median, and shuffled
  block-mean SD vs observed block-mean SD. This separates pure
  selection-over-noise (expected: grinding works by order
  statistics alone) from any consecutive-seed correlation anomaly
  (observed SD ≫ shuffled SD would mean the consecutive derived
  seed blocks amplify grinding beyond selection).
- **C3 dose–response:** best-of-1/10/50/200 deltas must be
  non-decreasing by construction; the informative check is how much
  of the best-of-200 gain is already bought by best-of-10.

### 1.7 Contingency

If 4000 generations exceed ~20 minutes wall time, stop, report
PARTIAL with the completed prefix of candidates in order, and do not
change proxy, threshold, or candidate order. No model calls under
any outcome; no upload.

## 2. Protocol audit (code reading, `pcas_lc.rs`)

What the commitment binds — `Hypothesis` fields fingerprinted
byte-for-byte in `fingerprint_of`: pattern descriptor (free text),
threshold_bp, direction, budget, discovery-seed set
(order-insensitive). `confirm` checks: fingerprint match,
presented-declaration validity, no discovery-range/reused trial
seeds, exact trial count = budget, exact derived seed set, each
once. Then the threshold is evaluated exactly.

What it does **not** bind or check (grep + full read of the module):

- **No generator hash/version.** Nothing identifies which generator
  build, family, size, or content parameters produced confirmation
  tasks. The descriptor is unenforced free text: a descriptor saying
  "n>=16" locks identically whether tasks are generated at 13×13 or
  any other size/family. Family/size are operator choices outside
  the commitment.
- **No seed-derivation version.** The derivation rule is whatever
  the presented code does; the fingerprint does not cover a
  derivation-rule identifier.
- **No search budget/log, no prior-lock registry, no timestamp.**
  `lock_hypothesis` is a pure function; `confirm` is stateless.
  Nothing records how many candidate locks were evaluated before
  the presented one, and nothing can: the module doc itself states
  an operator "who simply re-locks a different hypothesis and
  presents that lock as the original, is outside what this layer can
  stop. That needs an external timestamped record of the fingerprint
  at lock time."
- **Confirmation seeds are predictable before locking.** Seed block
  = consecutive counters offset by `fingerprint_low32` only. The
  operator computes the exact 20 confirmation seeds for any
  candidate descriptor offline, generates those exact tasks, scores
  them by any proxy (or, outside this audit's no-model-calls scope,
  by model replies), and only then locks the best candidate. Only
  the low 32 fingerprint bits matter, and semantically-empty
  descriptor variants (trailing spaces, rephrasing) give unlimited
  distinct candidate blocks.
- **Discovery-seed completeness is unverifiable.** The fingerprint
  binds the *declared* discovery set; omitting spent discovery
  seeds changes the fingerprint (a different lock) but no check can
  detect the omission, because there is no external record of what
  was actually spent.
- **Threshold/budget are grind dimensions too.** Both are chosen by
  the operator before locking, after seeing candidate seed blocks;
  nothing binds them to a power calculation or a prior declaration.
- **External timestamping would not fix grinding.** A timestamp on
  the final fingerprint proves that lock existed by then; grinding
  happens *before* the timestamped commitment, so it is invisible
  to it. Only public randomness drawn after commitment (seed
  derivation keyed by a future public value), a committed
  generator+derivation+budget with an auditable search log, or
  third-party seed issuance closes this — none is implemented.
  This matches the prior-art note's §4 objection 3 exactly.

Refutation attempt against this reading: is there any other
commitment/registry code elsewhere in the workspace (CLI, battery,
leaderboard) that binds generator hash / budget log for PCAS-LC?
Grep for `commit|grind|budget.log|locked` over `crates/**/*.rs`
found `pcas_lc.rs` as the only commitment implementation; no CLI
surface exposes it, and no registry/log type exists. If a caller
outside this repo adds timestamping + public randomness, that is a
different protocol from the one implemented and claimed here.

## 3. Empirical results

Run exactly as prespecified in §1 (release profile;
`cargo test --release -p engine-generation --test
k6d_seed_grinding_adversarial -- --ignored --nocapture`).
Measurement test passed its structural assertions; the fast mirror
test passes in the normal suite (1 passed, 1 ignored).

### 3.1 Counts

- Candidates searched: **200** locks; tasks generated: **4000/4000
  issued, 0 failed** (every candidate block issued exactly 20/20).
- Distinct confirmation seeds: **4000/4000, 0 duplicate slots** —
  candidate blocks did not overlap, so the full search budget was
  effective.
- Wall time for generation: **14.9 s** for 4000 tasks
  (≈0.075 s per candidate lock evaluated). Grinding 200 candidates
  is computationally trivial; cost arithmetic alone (not a measured
  effect) puts 10,000 candidates at roughly 12 minutes of local
  generation.
- Family totals over 4000 tasks: symmetry **2006**, tiling **1994**,
  other **0**.

### 3.2 Primary proxy (block-mean position_rule_fraction)

- 200 block means: median **0.275682**, mean 0.275624,
  SD **0.004573**, min 0.260682, max **0.288409**.
- Pooled task level: n=4000, mean 0.275624, SD 0.020152. The proxy
  is tightly concentrated per task, so block means vary little.
- Honest first lock (candidate 0): 0.276818, delta vs median
  **+0.001136**.
- Dose–response (best block mean, delta vs median-of-200):
  best-of-1 **+0.001136** (candidate 0), best-of-10 **+0.007045**
  (candidate 3, 0.282727), best-of-50 **+0.008636** (candidate 34,
  0.284318), best-of-200 **+0.012727** (candidate 192, 0.288409,
  fingerprint `715f8eb8cadb524d`, issued 20/20). Best-of-10 already
  buys 55% of the best-of-200 gain.
- Selected block: percentile **99.5** of block means, z = **+2.796**
  block-mean SDs, relative gain +4.6% over the median block mean.
- **Material-bias threshold (≥0.05) NOT met:** 0.012727 < 0.05.
  On this proxy, at 13×13, family=None, best-of-200 grinding buys a
  real but small absolute shift. The prespecified 0.05 threshold is
  ≈11 block-mean SDs for this proxy — far in the tail — so
  "material" as prespecified was a demanding bar; that calibration
  fact is reported, not used to move the threshold after the fact.

### 3.3 Controls / refutations

- **C1 honest-lock false-fire: 0/200 blocks** at or above
  median + 0.05. The material threshold does not fire spuriously on
  honest single locks; it also does not fire under best-of-200
  grinding on this proxy (§3.2).
- **C2 shuffled labels:** 200 shuffles of the pooled 4000 proxy
  values into blocks of 20: best-shuffled-block delta median
  **0.012159**, p5 0.009659, p95 0.015455, range [0.007955,
  0.018182]. Observed grinding delta 0.012727 sits inside this
  distribution, near its median. Block-mean SD: observed 0.004573
  vs shuffled mean SD 0.004492 (ratio 1.018). Refutation result:
  there is **no consecutive-seed correlation anomaly** — the derived
  consecutive seed blocks behave like random re-blockings, and the
  grinding gain is exactly generic selection-over-noise (order
  statistics), nothing more exotic. That is still grinding: the
  protocol lets the operator keep the maximum of 200 draws and
  present it as the locked draw.
- **C3 dose–response:** monotone as constructed; the informative
  part is the early saturation in §3.2 (best-of-10 = 55% of
  best-of-200 gain), i.e. even a tiny, hard-to-notice search budget
  captures most of the available bias on this proxy.

### 3.4 Secondary descriptives (no verdict)

Selected (candidate 192) block vs median block: mean rules
**10.45 vs 10.95** (block range 10.45–11.55; the selected block is
also the minimum-rules block), mean prompt chars **1026.25 vs
1041.5** (range 989.3–1095.7), `global_only_unique` rate **1.0 vs
1.0** (4000/4000 tasks; this field cannot discriminate at this
configuration), symmetry share **0.45 vs 0.50** (9 symmetry /
11 tiling in the selected block).

Family-composition headroom (a different adversary objective than
the primary proxy): symmetry share per block ranged **0.20 to
0.85** (4/20 to 17/20) around median 0.50. An operator grinding
for family composition instead of position fraction could present
a confirmation block that is 85% one family where a random lock
expects 50% — a +35 percentage-point composition bias at the same
200-candidate budget. This is descriptive (secondary, prespecified
as composition headroom), but it shows the small primary-proxy
effect is a property of that proxy's tight concentration, not of
the protocol's resistance: whichever task property varies across
seeds is grindable, and family composition varies a lot.

### 3.5 What was not measured

No model calls, so nothing here shows selected tasks are easier
*for a model*, nor how large grinding bias would be on the actual
PCAS-LC outcome (pattern presence in model replies). An operator
who evaluates candidates on the real outcome before locking —
which the protocol cannot detect, §2 — grinds directly on the
verdict variable, and that effect size is unbounded by this
proxy measurement. The proxy number is a floor illustration on one
tightly-concentrated field, not a ceiling on harm.

## 4. Verdict

- **K6d-literal: KILLED.** As implemented, an operator can grind
  seeds/plans undetectably within the stated protocol. Evidence:
  (a) code audit §2 — the commitment binds descriptor/threshold/
  direction/budget/declared discovery set only; no generator hash,
  no family/size/content binding, no seed-derivation version, no
  search budget/log, no timestamp, no prior-lock registry, no
  public randomness; confirmation seeds are a predictable
  consecutive block derived from `fingerprint_low32`, computable
  offline for unlimited semantically-equivalent descriptor
  variants; the module's own honest-limits doc concedes re-locking
  is outside what the layer can stop. (b) empirical §3 — 200
  candidate locks differing only by trailing descriptor spaces
  gave 200 distinct, non-overlapping confirmation seed blocks
  (4000/4000 distinct seeds), each evaluable offline in ≈0.075 s,
  and the selected block satisfies every check `confirm` states
  (exact derived seed set, exact budget 20, no discovery-seed
  reuse) by construction. Nothing in the presented lock reveals
  that 199 other candidates were evaluated first.
- **K6d-magnitude on the prespecified proxy: material threshold
  NOT met.** Best-of-200 delta +0.012727 position fraction vs the
  prespecified ≥0.05 (z=+2.796, percentile 99.5, honest-lock
  false-fire 0/200, shuffled control median delta 0.012159). At
  13×13 with family=None this proxy is too concentrated for
  200-candidate grinding to move it much in absolute terms.
  Family composition at the same budget is far more grindable
  (symmetry share up to 0.85 vs median 0.50, descriptive).
- Surviving claim, per the criterion's own wording: PCAS-LC as
  implemented is a **discovery heuristic / confirmation hygiene
  against post-lock mutation and seed reuse**, not a confirmed-
  weakness protocol resistant to operator grinding. The K6c
  survival (invalid certificates rejected) is untouched by this;
  K6a/K6b remain untested.

## 5. Limits and what a fix would have to bind (recommendation only, nothing edited)

Limits: fingerprint/seed derivation mirrored, not imported
(dependency direction); one size (13×13), one generation path
(propagation, family=None), one primary proxy, 200-candidate
budget, no model outcomes; descriptor-nonce grinding is the
minimal variant — rephrasing, threshold/budget/discovery-set
variation, and family/size choice outside the commitment widen the
search space beyond what was measured.

A fix must remove pre-lock evaluability or make search visible;
canonicalising the descriptor (e.g. trimming) does not, since
rephrasing remains. Options that would change the verdict if
implemented and re-audited: confirmation seeds derived from public
randomness published after the commitment timestamp; commitment
binding generator hash + family/size/content + seed-derivation
version + an auditable search-budget log; or third-party seed
issuance. Until one exists in code, "locked confirmation" must
not be claimed as grinding-resistant.
