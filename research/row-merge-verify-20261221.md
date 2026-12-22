# Exact row-merging verification (Team B, 2026-12-21)

Coordinator will independently rerun; this report is a claim, not evidence.
No publish/push/GitHub, no model/provider calls, no headline change,
`infer_kernel` remains disabled/diagnostic. Owned files only:
`crates/engine-complexity/examples/row_merge_measure.rs` (new),
`research/row-merge-verify-20261221.md` (this file),
`lean/RowMerge.lean` (new). No existing file edited.

## Claim under test and disclosure

Team C claimed identical-row merging gives **42x at 500–2000 classes**
and **778x at 44 atoms** with identical choice. That team's /tmp report
was lost 2026-12-21; the claim as stated here is all we have. Pool
construction, baseline, and implementation behind those numbers are
unknown, so interpretations are stated explicitly below and the pool was
not tuned to hit the claim.

## Verdict: PARTIALLY present — signature compression only; row merging MISSING

In `crates/engine-complexity/src/infer_kernel.rs` (1492 lines, read in
full for the relevant sections):

- `signature_eq` (line 613): same nonzero feature multiset (order
  insensitive, exact bits), same cost bits, same shortcut-risk bits.
  Duplicate atom entries stay distinct; zero entries are filtered.
- `signature_hash` (line 652): order-insensitive hash of the same
  signature; collisions resolved by `signature_eq`.
- `representatives` (line 683): one feasible lowest-id candidate per
  signature class (twin-scoped variant adds `twin_group` to the key).
- `select_kernel` (line 734) with `KernelConfig.compress` (default
  true): scores one representative per signature class.
- Test `compression_preserves_exact_argmax` (line 1311): 5000 pool,
  ≤24 signature classes, compressed vs raw chosen id identical, score
  diff < 1e-12.

There is **no identical-row merging anywhere in the crate** (grep for
`signature_eq|signature_hash|fn representatives|compress` outside
`infer_kernel.rs` finds only an unrelated comment in `dual_witness.rs`).
Feature-signature equality implies row equality, but row equality is
strictly coarser. Witnesses computed via public `likelihood_row` over
all 59 hypotheses (10 atoms), each pair getting 2/2 signature classes
from the library but bit-identical row matrices:

1. Undistinguished atom swap: `{(100,1.0)}` vs `{(101,1.0)}` — no
   hypothesis term references atoms 100/101; only total load (equal)
   enters `program_load`.
2. Split load: `{(100,0.5),(101,0.5)}` vs `{(102,1.0)}`.
3. Duplicate atom: `{(0,0.5),(0,0.9)}` vs `{(0,0.5),(100,0.9)}` —
   `feature()` is first-wins, the second entry enters only the total.
4. Saturation: `{(100,10000.0)}` vs `{(101,20000.0)}` — strict
   probability underflows to 0, profile adjustments are capped, rows
   bit-identical despite different totals. (At loads 100 vs 200 rows
   are *not* bit-identical: max row diff 7.661e-10, measured in an
   earlier run of this example; saturation merging needs the
   underflow regime.)
5. Zero entry `{(0,0.5)}` vs `{(0,0.5),(3,0.0)}`: signature classes
   1/2 — this one the library already merges.

Refutation / boundary witnesses:

- Permuted in-grammar `{(0,1.0)}` vs `{(1,1.0)}`: ordered row vectors
  differ (max row diff 5.880e-1); EIG is equal only because the MDL
  posterior is atom-symmetric. Ordered-row merging correctly does
  **not** merge these; merging them would be inexact under an
  asymmetric posterior.
- Near-identical `{(0,1.0)}` vs `{(0,1.0+1e-9)}`: rows differ
  (max diff 7.590e-10), must not merge, and neither in-example scheme
  merges them (2000/2000 classes in the adversarial pool below).
- Identical rows, different cost: merging on rows alone is wrong
  under a cost penalty. Both in-example keys include cost and
  shortcut-risk bits; Lean refutation `refute_row_only_key` covers
  the abstract form.

## What was implemented (in-example only, not library)

`examples/row_merge_measure.rs` compares four selectors on identical
pools/posteriors, asserting identical chosen id vs raw and score diff
< 1e-12 in every pool and trial:

- **raw**: library `select_kernel`, `compress: false`.
- **signature**: library `select_kernel`, `compress: true`.
- **row-literal**: group by bit-identical full row matrix (all
  hypotheses × 6 outcomes via public `likelihood_row`) + cost/risk
  bits; representative = feasible lowest id; score reps from cached
  rows. Grouping itself computes every candidate's rows
  (`rows_computed = pool`), which is the expensive part of scoring.
- **row-canonical**: group by a cheap sufficient statistic that
  implies bit-identical rows for any hypothesis set: cost bits, risk
  bits, total-load bits (summed in feature order, exactly as
  `program_load` does), and first-wins load bits for every atom
  referenced by some hypothesis term. Unreferenced atoms, later
  duplicates, and split loads enter only through the total.
  Sufficient, not necessary: saturation collisions (witness 4) are
  merged by row-literal but not row-canonical. Grouping is
  O(features) per candidate with a reusable key buffer,
  hash-then-exact-compare, splitmix-style hasher (disclosed
  asymmetry: library signature path uses std SipHash on a
  `(u64, u64)` key).

EIG scoring of reps replicates the library's mixed-row
mutual-information arithmetic in the same summation order
(epsilon/base are the ones the example constructs the posterior with);
the assert against the library raw score checks the replica each time.
Tie rule mirrors the library (score tolerance 1e-12, then lowest id).
Caveat: with a tolerance, near-tie chains are order-sensitive in
principle; merged reps have bit-identical scores, and exactness held
in all trials below, but the Lean proof is for the exact
lexicographic tie-break.

Exactness counts (asserted, penalties on: lambda_cost=0.3,
mu_shortcut=0.7; pools mix in-grammar / undistinguished / duplicate /
split / saturation (load 10000) / zero features, reversed ids):

- atoms=10 (59 hyps): **200/200 trials** identical chosen id and
  score < 1e-12 across raw/signature/row-literal/row-canonical.
  Mean classes of pool=120: signature 114.5, row 82.8, canonical
  112.2 (row < canonical because the load set includes the
  saturation value 10000, which canonical cannot merge).
- atoms=44 (994 hyps): **20/20 trials** identical. Mean classes of
  pool=150: signature 144.1, row 103.8, canonical 141.6.
- Tie/feasibility: shuffled ids in one row class, winner's seed then
  marked used — all schemes move to the feasible lowest id (7)
  identically.

## Measured speedups (this machine, release, median of repeats)

Machine: AMD EPYC 9D25, shared/contended cell (parallel teams);
absolute times vary between runs (e.g. row-canonical on
sigdup_classes500 measured 14.59x in the pasted run, 22.48x in the
previous run). Ratios below are from the pasted run; treat ±30% as
noise, orders of magnitude as the finding. One untimed warmup per
scheme, rotated scheme order per repeat.

Interpretations of the claim scales:

- "500–2000 classes": (A1) that many signature classes, each
  duplicated 25x, in-grammar features (row classes = signature
  classes, row merging adds nothing); (A2) that many signature
  classes collapsing to 3 row classes via an undistinguished atom,
  each signature duplicated 25x (where row merging can beat
  signature compression). 10 atoms, 59 hypotheses.
- "44 atoms": grammar hypotheses = 4 + 44 + 946 = **994**
  (the `MAX_KERNEL_HYPOTHESES` doc comment says 990; the code
  generates 994 — minor comment inconsistency, not fixed here as
  the file is not owned). (B1) pool 8000 distinct signatures
  collapsing to 3 row classes; (B2) 54 signatures duplicated over
  pool 8000 (existing signature compression, row = signature).

Results (speedup vs raw; full accounting in pasted output):

| pool | signature | row-literal | row-canonical |
|---|---|---|---|
| A1 sigdup 500 classes, pool 12500 | 24.25x | 2.23x | 14.59x |
| A1 sigdup 1000, pool 25000 | 22.99x | 1.68x | 21.37x |
| A1 sigdup 2000, pool 50000 | 22.07x | 1.71x | 21.61x |
| A2 rowcollapse 500 sig → 3 row, pool 12500 | 22.16x | 1.41x | **86.83x** (3.92x vs signature) |
| A2 rowcollapse 1000 sig → 3 row, pool 25000 | 22.50x | 1.76x | **96.12x** (4.27x vs signature) |
| A2 rowcollapse 2000 sig → 3 row, pool 50000 | 21.82x | 1.69x | **96.03x** (4.40x vs signature) |
| adversarial all-distinct rows, pool 5000 | 1.00x | 0.75x | 0.87x |
| adversarial near-identical 1e-9, pool 2000 | 0.99x | 0.75x | 0.90x |
| B1 atoms44 rowcollapse, pool 8000, 994 hyps | 1.03x | 1.91x | **1098.54x** (1065.59x vs signature) |
| B2 atoms44 sigdup54, pool 8000 | 174.25x | 1.75x | 160.65x |

Evaluated counts: raw evaluates the whole pool; signature evaluates
signature classes; row-literal evaluates row classes but computes
rows for the whole pool; row-canonical evaluates and computes rows
for row-canonical classes only (e.g. B1: 3 of 8000; A2: 3 of
12500–50000). Chosen id identical in 10/10 bench pools and 220/220
randomized trials.

## Claim adjudication

- **Literal identical-row merging (hash the full row matrix) does
  not reproduce either number**: 1.41x–2.23x vs raw in every pool,
  and 0.75x (slower than raw) when rows are all distinct or
  near-identical. This is structural, not an implementation miss:
  grouping costs one full row computation per candidate, the same
  work scoring does; it only saves the EIG log-arithmetic and
  mixed-row allocation. No pool construction fixes this for a
  single selection round.
- **Canonical-key row merging exceeds both numbers under stated
  conditions**: 86.83x–96.12x at 500–2000 signature classes
  collapsing to 3 row classes with 25x duplication (claim: 42x),
  and 1098.54x at 44 atoms / 994 hypotheses, pool 8000 collapsing
  to 3 row classes (claim: 778x). Conditions that make this true:
  row classes ≪ signature classes (undistinguished-atom variation),
  pool ≫ row classes, cheap O(features) key instead of row hashing,
  custom hasher, baseline = uncompressed library selection.
- Where row classes = signature classes (A1, B2), row merging adds
  nothing over existing signature compression (canonical 0.60x–0.98x
  vs signature; signature itself 22x–174x vs raw at duplication
  25x–148x). A 42x signature-compression ratio needs duplication
  ≳ 42x at 59 hyps; 778x at 994 hyps needs pool/classes ≳ 778
  (B2 at 148x duplication gives 174x).
- Other conditions under which large row-merging ratios would be
  honest, not measured here: (i) row grouping cached across many
  posterior updates (row classes are posterior-independent; grouping
  cost amortizes, per-round cost is reps only); (ii) twin-pair
  joint scoring, where pair count is quadratic in classes, so
  class reduction squares; (iii) baseline scoring via
  `expected_information_gain` per candidate (recomputes posterior
  probabilities per candidate) instead of `select_kernel`.

So: the claimed magnitudes are achievable, but only via a
canonical-key (sufficient-statistic) implementation or amortized
grouping on pools where row classes ≪ signature classes — not via
literal row hashing in a single round, and not on pools where
signature classes already equal row classes. If Team C measured
literal row hashing against a per-candidate-EIG baseline or with
precomputed rows, that would also explain their numbers; unknowable
from the lost report.

## Recommendation (not implemented in library this round)

Integrate row-canonical grouping as an additional compression mode
in `representatives` (key: cost bits, risk bits, total-load bits,
first-wins referenced-atom load bits; twin-scoped variant adds
`twin_group`), keeping signature compression as-is. It is exact
(same argmax/tie-break, 220/220 trials + Lean §1–2), never worse
than ~0.87x on adversarial all-distinct pools at 59 hyps, and
4x–1000x better than signature compression exactly when generated
pools vary along dimensions no hypothesis distinguishes — which is
the realistic case as atoms/modalities are added ahead of the
grammar. Do not integrate literal row hashing for single-round
selection (≤2.23x, often <1x); reserve it for cached/amortized
grouping or saturation-heavy pools. Note canonical misses
saturation merges; if saturated loads become common, a load-clamp
in the key (total and referenced loads above the underflow
threshold mapped to a sentinel) would recover most of them, but
that needs its own bit-exactness proof per hypothesis
capacity/profile and is not claimed here.

## Lean

`lean/RowMerge.lean` (185 lines, standalone, no Mathlib): §1 merging
by a key through which the penalized score factors, with
lowest-id representatives covering the pool, preserves the maximum
score; §2 representative of an optimal candidate is optimal
(exact tie-break), corollary existence of an optimal
representative; §3 refutations: row-only key (ignoring cost) and
near-identical merging. Compiled with Lean 4.36.0 toolchain
directly; `#print axioms` shows only `propext`/`Quot.sound`, zero
`sorryAx`. Not proven: Rust↔Lean correspondence, float
canonical-key implication (tested bit-exactly), any speedup,
twin-pair merging.

## Exact commands and outputs

```
$ export PATH="$HOME/.cargo/bin:$PATH" && cd ~/workspace/symbol-intelligence-2/rust && cargo run --release -p engine-complexity --example row_merge_measure
   Compiling engine-complexity v0.1.0 (/home/hatch/workspace/symbol-intelligence-2/rust/crates/engine-complexity)
    Finished `release` profile [optimized] target(s) in 3.91s
     Running `target/release/examples/row_merge_measure`
atoms=10 hyps=59 (4+10+45); atoms=44 hyps would be 4+44+946=994
witness undistinguished_atom_swap (100,1.0) vs (101,1.0), hyps over atoms 0..10: signature_classes=2/2 rows_bit_identical=true max_row_diff=0.000e0 eig_diff=0.000e0
witness split_load (100,0.5)+(101,0.5) vs (102,1.0): signature_classes=2/2 rows_bit_identical=true max_row_diff=0.000e0 eig_diff=0.000e0
witness duplicate_atom (0,0.5)+(0,0.9) vs (0,0.5)+(100,0.9) [first-wins + total]: signature_classes=2/2 rows_bit_identical=true max_row_diff=0.000e0 eig_diff=0.000e0
witness saturation (100,10000.0) vs (101,20000.0) [strict underflows to 0, profile capped: rows equal, canonical keys differ]: signature_classes=2/2 rows_bit_identical=true max_row_diff=0.000e0 eig_diff=0.000e0
witness permuted_in_grammar (0,1.0) vs (1,1.0) [ordered rows differ; EIG equal only under symmetric posterior]: signature_classes=2/2 rows_bit_identical=false max_row_diff=5.880e-1 eig_diff=0.000e0
witness near_identical (0,1.0) vs (0,1.0+1e-9) [must NOT merge]: signature_classes=2/2 rows_bit_identical=false max_row_diff=7.590e-10 eig_diff=4.230e-11
witness zero_entry (0,0.5) vs (0,0.5)+(3,0.0) [signature already merges]: signature_classes=1/2 rows_bit_identical=true max_row_diff=0.000e0 eig_diff=0.000e0
witness cost_differs_same_rows: raw chosen_id=1 (cheap id=1 must win under lambda_cost=0.5); row key includes cost/risk bits
tie: raw_id=9 row-lit_id=9 row-canon_id=9 row_classes=2 canon_classes=2
tie+used_seed: raw_id=7 row-lit_id=7 row-canon_id=7
exactness atoms10: 200/200 trials identical chosen id + score<1e-12 (raw vs signature vs row-lit vs row-canon); mean classes pool=120 signature=114.5 row=82.8 canonical=112.2
sigdup_classes500_dup25: pool=12500 hyps=59 repeats=5 chosen_id=390 score=0.071874750631
  raw       classes=12500 evaluated=12500 rows_computed=12500 median_ms=97.707
  signature classes=500 evaluated=500 rows_computed=500 median_ms=4.030 speedup_vs_raw=24.25x
  row-lit   classes=500 evaluated=500 rows_computed=12500 median_ms=43.876 speedup_vs_raw=2.23x
  row-canon classes=500 evaluated=500 rows_computed=500 median_ms=6.698 speedup_vs_raw=14.59x speedup_vs_signature=0.60x
sigdup_classes1000_dup25: pool=25000 hyps=59 repeats=5 chosen_id=990 score=0.072579277253
  raw       classes=25000 evaluated=25000 rows_computed=25000 median_ms=184.080
  signature classes=1000 evaluated=1000 rows_computed=1000 median_ms=8.007 speedup_vs_raw=22.99x
  row-lit   classes=1000 evaluated=1000 rows_computed=25000 median_ms=109.557 speedup_vs_raw=1.68x
  row-canon classes=1000 evaluated=1000 rows_computed=1000 median_ms=8.612 speedup_vs_raw=21.37x speedup_vs_signature=0.93x
sigdup_classes2000_dup25: pool=50000 hyps=59 repeats=5 chosen_id=1990 score=0.074088953112
  raw       classes=50000 evaluated=50000 rows_computed=50000 median_ms=365.829
  signature classes=2000 evaluated=2000 rows_computed=2000 median_ms=16.575 speedup_vs_raw=22.07x
  row-lit   classes=2000 evaluated=2000 rows_computed=50000 median_ms=214.475 speedup_vs_raw=1.71x
  row-canon classes=2000 evaluated=2000 rows_computed=2000 median_ms=16.928 speedup_vs_raw=21.61x speedup_vs_signature=0.98x
rowcollapse_sigclasses500_dup25: pool=12500 hyps=59 repeats=5 chosen_id=0 score=0.071351923147
  raw       classes=12500 evaluated=12500 rows_computed=12500 median_ms=91.195
  signature classes=500 evaluated=500 rows_computed=500 median_ms=4.115 speedup_vs_raw=22.16x
  row-lit   classes=3 evaluated=3 rows_computed=12500 median_ms=64.846 speedup_vs_raw=1.41x
  row-canon classes=3 evaluated=3 rows_computed=3 median_ms=1.050 speedup_vs_raw=86.83x speedup_vs_signature=3.92x
rowcollapse_sigclasses1000_dup25: pool=25000 hyps=59 repeats=5 chosen_id=0 score=0.071351923147
  raw       classes=25000 evaluated=25000 rows_computed=25000 median_ms=180.606
  signature classes=1000 evaluated=1000 rows_computed=1000 median_ms=8.027 speedup_vs_raw=22.50x
  row-lit   classes=3 evaluated=3 rows_computed=25000 median_ms=102.822 speedup_vs_raw=1.76x
  row-canon classes=3 evaluated=3 rows_computed=3 median_ms=1.879 speedup_vs_raw=96.12x speedup_vs_signature=4.27x
rowcollapse_sigclasses2000_dup25: pool=50000 hyps=59 repeats=5 chosen_id=0 score=0.071351923147
  raw       classes=50000 evaluated=50000 rows_computed=50000 median_ms=363.730
  signature classes=2000 evaluated=2000 rows_computed=2000 median_ms=16.672 speedup_vs_raw=21.82x
  row-lit   classes=3 evaluated=3 rows_computed=50000 median_ms=215.343 speedup_vs_raw=1.69x
  row-canon classes=3 evaluated=3 rows_computed=3 median_ms=3.788 speedup_vs_raw=96.03x speedup_vs_signature=4.40x
adversarial_all_distinct_rows: pool=5000 hyps=59 repeats=9 chosen_id=4990 score=0.079641097044
  raw       classes=5000 evaluated=5000 rows_computed=5000 median_ms=26.449
  signature classes=5000 evaluated=5000 rows_computed=5000 median_ms=26.567 speedup_vs_raw=1.00x
  row-lit   classes=5000 evaluated=5000 rows_computed=5000 median_ms=35.389 speedup_vs_raw=0.75x
  row-canon classes=5000 evaluated=5000 rows_computed=5000 median_ms=30.405 speedup_vs_raw=0.87x speedup_vs_signature=0.87x
adversarial_near_identical_1e-9: pool=2000 hyps=59 repeats=9 chosen_id=1999 score=0.071645933991
  raw       classes=2000 evaluated=2000 rows_computed=2000 median_ms=10.375
  signature classes=2000 evaluated=2000 rows_computed=2000 median_ms=10.509 speedup_vs_raw=0.99x
  row-lit   classes=2000 evaluated=2000 rows_computed=2000 median_ms=13.918 speedup_vs_raw=0.75x
  row-canon classes=2000 evaluated=2000 rows_computed=2000 median_ms=11.541 speedup_vs_raw=0.90x speedup_vs_signature=0.91x
atoms=44 hyps=994
exactness atoms44: 20/20 trials identical chosen id + score<1e-12 (raw vs signature vs row-lit vs row-canon); mean classes pool=150 signature=144.1 row=103.8 canonical=141.6
atoms44_rowcollapse_pool8000: pool=8000 hyps=994 repeats=3 chosen_id=0 score=0.006513658697
  raw       classes=8000 evaluated=8000 rows_computed=8000 median_ms=1010.004
  signature classes=8000 evaluated=8000 rows_computed=8000 median_ms=979.712 speedup_vs_raw=1.03x
  row-lit   classes=3 evaluated=3 rows_computed=8000 median_ms=529.936 speedup_vs_raw=1.91x
  row-canon classes=3 evaluated=3 rows_computed=3 median_ms=0.919 speedup_vs_raw=1098.54x speedup_vs_signature=1065.59x
atoms44_sigdup54_pool8000: pool=8000 hyps=994 repeats=3 chosen_id=45 score=0.008743435038
  raw       classes=8000 evaluated=8000 rows_computed=8000 median_ms=990.855
  signature classes=54 evaluated=54 rows_computed=54 median_ms=5.686 speedup_vs_raw=174.25x
  row-lit   classes=54 evaluated=54 rows_computed=8000 median_ms=564.944 speedup_vs_raw=1.75x
  row-canon classes=54 evaluated=54 rows_computed=54 median_ms=6.168 speedup_vs_raw=160.65x speedup_vs_signature=0.92x
ALL ASSERTIONS PASSED
```

```
$ cd ~/workspace/symbol-intelligence-2/rust/lean && ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean RowMerge.lean; echo "exit=$?"
'RowMerge.le_maxScore' depends on axioms: [propext]
'RowMerge.maxScore_le_of_forall_le' depends on axioms: [propext]
'RowMerge.row_merge_preserves_max' depends on axioms: [propext, Quot.sound]
'RowMerge.representative_of_optimal_is_optimal' depends on axioms: [propext, Quot.sound]
'RowMerge.exists_optimal_representative' depends on axioms: [propext, Quot.sound]
'RowMerge.refute_row_only_key' does not depend on any axioms
'RowMerge.refute_near_identical_merge' does not depend on any axioms
exit=0
```

Rerun commands:

```
export PATH="$HOME/.cargo/bin:$PATH"
cd ~/workspace/symbol-intelligence-2/rust
cargo run --release -p engine-complexity --example row_merge_measure
~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean lean/RowMerge.lean
```
