# Open-source code engines vs Mizan Code Atlas — measured on Mizan

Date: 2026-12-20. Local only; nothing uploaded.

## Verdict

No single external tool replaces the atlas for Mizan's specific job, because
none natively links Rust segments to proof cards and Lean files, reports
deviation from Mizan's declared architecture, or applies the engine's
pattern/deviation vocabulary to code. But the external specialists beat the
atlas decisively at their own jobs, and a combined external stack is faster
and more accurate than the atlas for search, crate dependencies, internal
module graphs, and duplicate detection. The atlas's current compiler-mode
impact result is materially inflated by a local-symbol identity bug found in
this comparison, so its strongest claimed advantage is not yet trustworthy
until that bug is fixed.

## Setup

Same project snapshot: 77 Rust files / 106,106 physical lines, 52 Lean files
/ 55,824 lines, 77 proof cards / 3,133 lines.

Newly downloaded/installed for this comparison, in an isolated npm prefix:

- ast-grep 0.51.4, MIT.
- jscpd 5.4.4, MIT.
- Both together: 12.397 s install, 108 MB.

Already installed locally and used as-is:

- ripgrep 14.1.0, MIT OR Unlicense.
- rust-analyzer 1.100.1 / SCIP, MIT OR Apache-2.0.
- cargo-modules 0.28.0, MPL-2.0.
- cargo-depgraph 1.6.0, GPL-3.0-or-later. External comparison only; its code
  must not be merged into Apache-2.0 Mizan.
- tokei 15.0.0, MIT OR Apache-2.0.

Mizan Code Atlas is Apache-2.0 with the project, Python stdlib only,
980 lines plus 277 lines of tests and 177 lines of Lean tooling proofs.
Generated atlas output present locally was 157 MB, including a 20 MB SCIP
index and a 14 MB graph cache.

Timings below are medians of 5 runs for fast commands and 3 for slow graph
commands, on this workspace, warm filesystem cache unless stated.

## Task 1: find definitions named `verdict`

Ground truth: exactly 3 definitions.

- ripgrep regex: 3/3, median 0.0103 s. Winner.
- ast-grep: 3/3 structural matches, but needed two patterns (free function
  and `pub fn` method), median 1.8043 s for both. Most precise semantics,
  slowest and hardest query syntax.
- Atlas `--search "fn verdict"`: 7 substring matches in 0.1255 s, so recall
  3/3 but precision 3/7 for this task; it has no regex or AST pattern mode.
  It does add stable numeric line IDs the others do not print.

## Task 2: inventory and line counts

- tokei: median 0.0996 s. Lean exact: 52 files / 55,824 lines. Rust:
  77 files, but code+comments+blanks sums to 96,055 because 10,051 doc-comment
  lines are classified as embedded Markdown blobs; the physical total is
  106,106. Proof cards: 77 Markdown files / 3,133 lines.
- Atlas: exact 77 Rust / 52 Lean / 77 proof cards / 161,930 indexed lines,
  but building the graph took about 3.5 s without SCIP and about 5.9 s with
  an existing SCIP index; generating that index fresh with rust-analyzer
  took 43.137 s and produced 20 MB.

tokei wins speed; atlas wins project-specific exactness in one model.

## Task 3: relations and dependencies

- cargo-depgraph, workspace only: 10 crates, 36 normal dependency edges,
  median 0.0965 s. Focus on engine-verify: 8 crates, 21 edges, 0.1212 s.
- Atlas D2 declared dimension: 37 cargo dependency edges because it also
  counts the engine-audit dev-dependency on engine-generation, without
  labelling normal vs dev. Both counts are defensible; depgraph's semantics
  are clearer and it is far faster for this slice.
- cargo-modules, engine-verify internal graph: 329 edges, median 11.0123 s;
  with `--cfg-test`: 442 edges, 7.0031 s; focused on `scoring`: 178 edges,
  6.8119 s. It gives a real internal module/item graph no other compared
  tool gives, but only inside one crate and slowly. Usability incident:
  `--layout none` exits 0 with 0 bytes of output, silently.
- Atlas graph: 15,811 reported nodes and 75,259 edges with SCIP
  (D1 structure 7,442; D2 declared 423; D3 semantic 67,210; D4 proof 184),
  spanning crates, files, symbols, Lean files, and proof cards. That breadth
  is unique here. But see the local-symbol bug below: reported node count
  and impact are wrong in compiler mode.

## Task 4: impact of changing `scoring.rs`

Atlas warm-cache query: median 0.6776 s, 617 impact nodes. Cold graph
rebuild with existing SCIP: median 6.674 s. Without SCIP the approximate
graph reports 226 impact nodes.

Critical accuracy finding: SCIP local symbols are named `local 0`,
`local 1`, ... and are scoped to one document. The atlas uses the raw symbol
string as global node identity, merging every document's locals into shared
nodes. In this index 77,704 of 212,735 occurrences (36.5%) are locals, with
22,917 local definitions collapsed into 1,514 raw local IDs.

Rebuilding with document-scoped local identity gives 37,214 nodes instead of
15,811, and scoring impact of 491 nodes instead of 617. Depth 1 becomes
5 files and 5 proof cards instead of 68 files and 68 proof cards; depth 2
becomes 4 nodes instead of 67. The corrected referencing files are exactly
the 5 files containing non-local references to scoring definitions
(102 non-local definitions, 1,064 reference occurrences, 82 referenced
symbols). So the atlas impact concept is right and, once fixed, its answer
is the most useful one here; the current shipped number is inflated by
126 nodes and must not be quoted as precise blast radius.

Comparators on the same question:

- ripgrep `scoring`: 136 lines in 44 files, median 0.0181 s. Fastest, but
  text mentions, not impact; most hits are unrelated uses of the word.
- cargo-depgraph focus: shows which crates depend on engine-verify
  (8 crates / 21 edges) in 0.1212 s, but no file, symbol, test, or proof
  granularity.
- cargo-modules focus: 178 internal edges in 6.8119 s, inside engine-verify
  only, no reverse workspace or proof impact.
- rust-analyzer SCIP alone: compiler-accurate raw occurrences
  (76 documents, 28,582 definitions, 184,153 references; the cfg(kani) file
  is not indexed), but no impact query, proof dimension, or deviation
  report; a consumer must build that layer, which is what the atlas does.

## Task 5: proof linkage

Atlas is the only compared tool with this dimension: D4 has 184 exact edges,
77 proof-card-to-segment and 107 proof-card-to-Lean mentions. The companion
proof-map check validates 77/77 segments in median 0.1017 s and reports
correspondence levels (6 direct-model, 39 partial-model, 22 empirical-only,
10 interface-only). External tools can only text-search the cards; none
knows the segment/card/Lean contract or fails when a source hash changes.

## Task 6: compression candidates

- jscpd, Rust, min 5 lines / 50 tokens: median 0.6704 s; 431 exact token
  clones, 4,793 duplicated lines, 4.52% of 106,021 counted lines, across
  73 sources. Largest clone: 78 lines. This is a far stronger duplicate
  signal than the atlas's identical-single-line counting.
- jscpd has no Lean format: `--format rust,lean` fails loudly. Adding
  Markdown finds 253 clones / 2,506 duplicated lines, mostly the repeated
  proof-card template, which is not code compression.
- Atlas: top-50 identical normalized lines across Rust+Lean account for
  1,064 potentially saved lines, but the top candidates are derive
  attributes, assertions, and `simp` lines that are usually not removable.
  Its advantage is coverage of Lean and the proof/test acceptance gate
  around candidates, not candidate quality.

jscpd wins duplicate detection outright; atlas should consume a signal like
this rather than compete with line counting.

## Task 7: patterns and deviation

Atlas `--patterns` (warm): median 0.9075 s; 7 of 10 crates show a systematic
dominant-relation pattern under the engine rule, and deviation from the
declared architecture is 0 layering violations, 0 crate cycles, 0 Rust files
without proof cards. No compared external tool reports Mizan's declared
architecture deviation or relation-pattern fingerprints. Honest limit from
the atlas docs stands: the dominant pattern is mostly semantic-dimension
share, which is near-trivial by construction, and the semantic dimension is
affected by the local-symbol bug.

## Scores for Mizan's job

Weights: speed 15, relation accuracy 25, impact 20, proof linkage 15,
compression 10, usability/install/license 15. Scores are judgment from the
measured tasks above, not a universal ranking.

- Mizan Code Atlas: about 62/100 today. Proof linkage and breadth carry it;
  search precision, compression quality, cold speed, and the local-symbol
  impact bug cost it. Fixing local-symbol scoping and consuming a real
  duplicate signal would raise it materially.
- Combined external stack (ripgrep + ast-grep + cargo-depgraph +
  cargo-modules + jscpd + tokei + rust-analyzer): about 78/100 for generic
  code intelligence, but still 0 on proof linkage and declared-architecture
  deviation without building a Mizan-specific layer.
- Best single specialists: ripgrep for search speed, ast-grep for structural
  search/rewrite, cargo-depgraph for crate graph, cargo-modules for internal
  graph, jscpd for duplication, tokei for counts, rust-analyzer for semantic
  truth. None is a whole replacement.

## Recommendation

Keep the atlas as the Mizan-specific integration layer, fix document-scoped
local symbols before quoting impact numbers, and stop competing with
specialists where they are stronger: use ripgrep-class search semantics,
depgraph-class manifest parsing with normal/dev labels, and a token-clone
signal for compression candidates. The defensible advantage remains the
composition: typed multilayer relations plus proof dimension plus deviation
plus pattern fingerprints in one queryable graph. That advantage is real but
currently dented by the impact bug; the external engines are stronger
engines, the atlas is the stronger Mizan-specific map once corrected.
