# Mizan Code Atlas — the engine's generalized algorithm, applied to its own code

## Why this ships with the project

Mizan's code is large and genuinely hard to hold in one head, human
or model: 238 Rust files (408,667 lines) across eighteen crates, plus 163 Lean
files (116,457 lines) and 238 proof cards (2026-12-30, `docs/FACTS.json`). A newcomer — or a model asked
to change one precise region — needs to know what connects to what,
what a change would touch, and where reality departs from the
declared architecture. So the project ships its own map-maker:
the Rust `code_atlas` binary (`cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root .`,
crate `mizan-atlas-tools`, converted from the former
`tools/code_atlas.py`), with committed views in
[`docs/code-atlas/`](code-atlas/) and generated data in
`tools/code-atlas/out/` (git-ignored).

The atlas is not a separate idea bolted on. It is the **same
generalized algorithm** as the measurement engine, pointed at code:

| Engine concept | Atlas instance |
|---|---|
| degrees of freedom | nodes: crates, files, items, symbols, proof cards |
| typed relations between them | edges, one relation *dimension* per kind |
| deviation from the proven ideal | deviation from the declared architecture (layering, cycles, proof coverage), listed exactly |
| adversarial attack / weakness probe | impact query: what depends on this, through which dimensions, to what depth |
| error-pattern fingerprint | per-node degree-by-dimension + risk/complexity features |
| compression with a certificate gate | duplicate candidates that may only be accepted through tests + equivalence + Lean spec preservation |
| numeric identity per cell | stable hash ID per node, line, and token for precise search/edit targeting |

Improving the generalized machinery (typed relations, deviation,
impact, gated compression) improves both the measurement engine and
this map; that is the point of building it from the same algorithm.

## Relation dimensions: what "beyond 3D" honestly means

Relations are kept in separate typed layers — a multilayer graph —
instead of being flattened into one picture:

- **D1 structure** — containment: crate → file → item (exact).
- **D2 declared** — Cargo path/workspace dependencies (exact,
  manifest is source of truth) and `use` statement text
  (declared-text; resolution not checked).
- **D3 semantic** — definition / reference / import occurrences.
  **Compiler-accurate** when a rust-analyzer SCIP index is supplied;
  otherwise a precision-first resolver (explicit imports/aliases,
  qualified paths, module declarations; comments/strings stripped;
  ambiguity emits no edge) labelled `approximate` on every edge.
- **D4 proof** — proof-card → its Rust segment (path-exact) and
  proof-card → Lean files it explicitly declares in the canonical
  section or a Proof:/Lean: label.  Prose mentions are recorded
  separately and are never proof edges.
- **D5 duplication** — repeated normalized 5-line sequences; a
  compression *signal*, never an automatic deletion.
- **D6 impact** — derived reverse reachability (change propagation),
  computed per query, optionally restricted to named dimensions.

The 2D, 3D, and impact-risk pictures in `docs/code-atlas/` are
*projections* of these dimensions plus node features (size, layer,
degree, risk proxy). A projection provably loses information
(`tools/code-atlas/CodeAtlasProofs.lean`:
`projection_loses_information`, `projection3d_loses_information`),
so the JSON graph and the queries are the source of truth; the
picture is for exploration.

### Is jumping above 3D innovative?

Honestly: **not by itself.** Multilayer networks with tensor /
supra-adjacency representations, hypergraphs, graph embeddings,
software cities, and 3D dependency views all exist in the research
and tooling literature; SCIP/rust-analyzer already provides
compiler-accurate definition/reference edges, and Lean-certified
refactoring is known work. Drawing code in 4D/5D/6D is not a new
invention, and this project does not claim it is.

What can be distinctive here is the **composition**, stated narrowly:
one generalized deviation/pattern engine over a typed multilayer
code graph, with proof-card links as a first-class dimension,
numeric line/token identity, architecture-deviation reporting,
impact probes per dimension, and compression candidates gated by
tests and Lean spec preservation. That claim still needs empirical
use (does it make changes faster/safer here?) before it is evidence,
not just architecture.

## Measured on this codebase (2026-12-21, local)

With `rust-analyzer scip` (rust-analyzer 1.100.1, ~57 s indexing):

- Historical snapshot (2026-12-21): 78 Rust files, 53 Lean files, 78 proof cards, 164,770 indexed lines.
- 38,070 nodes, 77,020 edges: D1 7,622 · D2 430 · D3 68,782 ·
  D4 186. By precision: compiler 68,715 · exact 7,845 ·
  declared-text 460 · approximate 0. (Node count rose when SCIP
  local symbols were scoped per document — 23,374 local symbol
  nodes — and 19 multi-definition per-target symbols such as
  `crate/` and `main().` were scoped per Cargo target; merging
  either identity was a measured impact-precision failure.)
- SCIP: 77 documents, 29,222 definition occurrences, 187,979
  reference occurrences (aggregated into file→symbol edges).
  `crates/engine-verify/src/kani_proofs.rs` is **not indexed**
  (cfg(kani)-gated under the default cfg) and is named in the
  summary, not silently absent. Duplicate per-target symbols
  (crate roots / test modules) are scoped to their Cargo target
  root, never merged across targets.
- Impact example (re-measured after the 2026-12-20 accuracy
  fixes): changing `crates/engine-verify/src/scoring.rs` reaches
  exactly 5 new files/cards at depth 1 — the 4 files that
  reference its non-local symbols (`engine-cli` lib/main,
  `engine-verify` lib, its proptest file) plus its proof card,
  matching independently recomputed SCIP truth (precision and
  recall 1.000; before the fix direct precision was 0.074 with
  63 false positives from merged local symbols). Depth 2 adds
  6 files/cards, depth 3 adds 2 cards; 2,400 impact nodes total
  within depth 3 including contained/defined symbols. Depth
  counts dependency steps between files/cards, with same-file
  symbol expansion free, so transitive dependents are reached
  through the symbols a dependent file defines.  This is a
  conservative file-unit closure: every contained/defined unit of
  a reached file is listed, so the node count is not an exact
  symbol-level blast radius.
- Deviation from declared architecture: **0** crate-layering
  violations, **0** crate dependency cycles, **0** Rust files
  without a proof card.
- Compression candidates are repeated 5-line blocks, not single
  lines (single-line repetition was a weak signal): top 50 sum
  to 1,875 window-saved lines, but overlapping windows inflate
  that sum, so it is an upper-bound signal only — acceptance
  still requires the impact + test + proof gate, and shorter is
  not automatically clearer or stronger.

Without a SCIP index the same tool runs in seconds and labels every
semantic edge `approximate`; it never silently upgrades precision.

Measured speed (2026-12-20, this workspace): a cold impact query
rebuilds the whole graph in ~9s. Queries no longer write the
tens-of-MB views by default (`--write` opts in), and plain search
has a fast path that scans files directly without building the
graph: `--search "fn verdict"` takes ~0.11s (7 matches, stable line
IDs identical to the graph index), versus seconds when search was
routed through the graph build. Repeat impact queries load a
fingerprint-checked JSON cache (`--no-cache` forces a rebuild; any
edited source, manifest, proof card, or SCIP index invalidates it):
`--impact scoring.rs --depth 1` then takes ~1.0s (the content
fingerprint hashes every input, so warm is not free; accuracy was
prioritized over the old size+mtime fingerprint). The cache fingerprint is a content hash
of every input plus this tool's own source and schema version,
so an algorithm fix invalidates pre-fix caches. Incident found and fixed in the same round: the first cache
used pickle, whose loading can execute code; the cache is now inert
JSON (14 MB, edges as compact arrays, line index omitted) and the
old pickle file is never read. Whether this speeds up real
development tasks by the estimated 25–40% overall is still
unmeasured; it needs timed before/after tasks, not this query
benchmark alone.

Pattern layer (same generalized algorithm as the engine): each
file's relation fingerprint is its directed in/out
degree-by-dimension vector (12 values, occurrence-weighted), so
"referenced by many" and "references many" no longer share a
fingerprint. `--similar FILE` ranks files by Bray–Curtis
similarity on log1p-transformed vectors (raw degrees saturate
near 1 because the semantic dimension dominates; both scores
are reported). Honest weakness, measured on all 2,926 Rust file
pairs: log similarity median 0.897 with 48.7% of pairs above
0.9 — the fingerprint mostly encodes file size / reference
volume, so similarity is a coarse grouping signal, not evidence
of shared structure, and it has no labelled ground truth yet.
`--patterns` reports systematic dominant-relation patterns per
crate under the engine's rule (≥3 files and ≥34% of the crate),
with the standout dimension measured against the crate median.
Measured on this codebase: 7 of 10 crates show a systematic
pattern, mostly semantic-dimension standout at 50–78% share —
real but near-trivial, since semantic coupling dominates by
construction; deviation from the declared architecture is 0
(relative score 1.0). Planted-pattern strength test: at least
9/10 planted crates detected, at most 1/10 mixed crates false
alarms (asserted in the Python original's test suite, 30 tests,
at that measurement; the Rust conversion is differential-tested
against that original).

## Usage

```sh
# Fast approximate map + views + summary
cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root .

# Compiler-accurate semantic dimension (about a minute here)
cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root . --run-scip

# What depends on this file/symbol, through which dimensions?
cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root . --impact scoring.rs --depth 2
cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root . --impact verdict --dimensions D3_semantic,D4_proof

# Precise line search with stable numeric IDs (fast path, no graph)
cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root . --search "fn verdict"

# Exact declaration search (syntax-level; calls/mentions excluded)
cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root . --definitions verdict

# Relation-fingerprint similarity and systematic patterns
cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root . --similar scoring.rs --top 5
cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root . --patterns

# Measured drift/signal audit and guarded unproven suggestions
cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root . --audit
cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root . --suggestions
cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root . --fuzz-plan          # executes nothing
cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root . --run-fuzz --fuzz-limit 1
cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root . --write-baseline atlas-baseline.json
cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root . --baseline atlas-baseline.json --audit

# Local vs GitHub remote: what exists here but not there (or differs)?
cargo run --locked -p mizan-atlas-tools --bin atlas_remote_diff -- --fetch-remote \
    --write-remote-manifest /tmp/remote-manifest.json
cargo run --locked -p mizan-atlas-tools --bin atlas_remote_diff -- \
    --remote-manifest /tmp/remote-manifest.json --depth 2

# Tests (Rust crate tests; the Python originals' suites were the
# differential-testing oracle for the conversion)
cargo test --locked -p mizan-atlas-tools

# Atlas laws in Lean (tooling proof, beside the tool)
lean tools/code-atlas/CodeAtlasProofs.lean
```

Generated outputs (`atlas.json`, `line-index.json`, `index.scip`,
views, `summary.json`) land in `tools/code-atlas/out/` and are
git-ignored — they are large and reproducible. The small committed
views and summary in `docs/code-atlas/` are regenerated from the
same run; if they disagree with a fresh run, the fresh run wins and
the committed copies should be refreshed in the same change.

## Local-vs-remote diff layer

The Rust `atlas_remote_diff` binary (`cargo run --locked -p mizan-atlas-tools --bin atlas_remote_diff --`,
added 2026-12-20 as `tools/atlas_remote_diff.py` at Mohamed's request)
compares the local publishable manifest — the same file definition
and named exclusions as the upload gate in
the Rust `publish_corrections` binary, each file hashed with SHA-256 and
its git blob SHA-1 — against a remote manifest, and classifies
every path as identical, differing, local-only, or remote-only,
with counts over both denominators. Deliberate exclusions (for
example `.github/workflows/release.yml`, which the connector
cannot write) are listed with reasons, never silently dropped;
symlinked files or directories stop the run instead of being
followed. For each differing or local-only file, the layer runs
exact-path reverse impact over the atlas D1–D4 graph (default
depth 2) and names the reached files and proof cards that must be
re-checked; a path with no atlas node is reported as
impact-not-computed, not zero impact, and remote-only files get no
local impact claim.

The evidence rule is the point: remote state is claimed only from
a readback manifest — a complete remote tree traversal at a named
commit with the branch head re-checked afterwards
(`--fetch-remote` builds one through the GitHub connector read
tools and aborts if the head moves mid-traversal). A saved,
partial, or hand-written manifest still diffs, but at claim level
`unverified-remote-manifest` with verdict `unknown`: an empty diff
against unverified evidence is never reported as matching GitHub.
Exit codes separate the three outcomes (0 verified match,
3 verified difference, 4 unknown; `--require-match` collapses to a
single gate failure), and the publish gate runs
the atlas crate tests so a regression in this rule
blocks uploading. Hash equality proves byte identity only — not
that either side is correct, proven, or safe to publish; publishing
itself stays with the evidence-gated publish tool.

## Compression gate

A duplicate candidate becomes a refactor only through the loop:
candidate → impact set → proposed extraction (one shared helper /
one clear abstraction, not mechanical deletion) → full tests +
direct Rust tests + fuzz → Lean equivalence/spec-preservation certificate
where a semantic model exists → accept or reject. The objective is
clarity + proof strength + development speed at huge code size, not
minimum lines. `CodeAtlasProofs.lean` proves the abstract laws
(dedup preserves membership; a semantics-preserving refactor
preserves every spec; adding a dimension only grows impact;
restricting dimensions only shrinks it) and refutes the overclaims
(projection loses information; equal numeric codes need
injectivity; equal impact sets do not determine the relations). It
does not prove that any particular Rust refactor preserves behavior.

## Deeper atlas: extraction inference, drift audit, guarded suggestions

Added 2026-12-20, evaluated and tested locally only (synthetic
planted workspaces plus Mizan itself; no external project was
downloaded or run for this round).

**Extraction-link inference** (`extraction_links = "infer"`, the
default; `"off"` disables it). Accepted evidence, strongest first:
an explicit generated-from/source Rust path in the Lean header
(`declared-text`); an extraction config (`Charon.toml`/`hax.toml`,
parsed as inert TOML text) naming both endpoints plus at least two
globally-unique item-name matches; or at least three
globally-unique distinctive item matches (Rust
fn/struct/enum/trait/type/const/static against Lean
def/structure/inductive, normalized snake/camel, generic names
excluded) plus a Hax/Aeneas/Charon fingerprint on either side and
a mutual unique best candidate. Ties, non-mutual bests, names that
are not globally unique, and matches without a tool fingerprint
emit **no edge** and are recorded in
`extraction_link_ambiguities`. Candidate pairs are found through
an inverted index over unique names, not a Rust x Lean scan.
Feasibility limit, stated plainly: this infers a *file relation*
from textual evidence; it does not prove the Lean file verifies
the Rust file, and extraction that renames items systematically
or splits one Rust file across many Lean files will mostly be
refused as ambiguous rather than guessed. Declared
`proof_link_pairs` remain the exact route.

**Security/drift audit** (`--audit`, `security_audit` in the
graph and summary). Measured textual signals with denominators:
Rust `unsafe`, Lean `sorry`/tactic-`admit`, Lean `axiom`
declarations — counts, files, per-1000-lines, capped examples.
These are review surface, never vulnerability claims. Proof-card
drift compares each card's recorded source SHA-256 with the
current segment hash: matched, drifted (listed exactly), or
unchecked (no hash/segment). An optional hash baseline
(`--write-baseline PATH` writes current hashes explicitly;
`--baseline PATH --audit` or config `audit_baseline` compares)
classifies changed/added/removed/unchanged files and linked
Rust-Lean pairs as code-changed/proof-unchanged (a
re-verification candidate, not proof of invalidity),
proof-changed/code-unchanged, or both-changed. Without a declared
baseline the audit says so; card-hash drift is then the only
drift measurement. Limit: hash equality shows the file did not
change, not that the proof is correct; hash inequality shows it
changed, not that the proof broke.

**Guarded suggestions** (`--suggestions`,
`suggestions_unproven`). A separate section proposing proof
cards for uncarded Rust files, declared-link review for unlinked
Lean files, re-verification for drifted cards and
changed-code/unchanged-proof pairs, boundary fuzz cases for
unsafe hotspots, sorry/axiom review, and gated compression
review. Every suggestion carries
`status: "unproven_suggestion"`, `claimed_as_proven: false`,
its evidence, and the acceptance gates (review; Lean build with
no `sorryAx` where a Lean claim is made; direct Rust tests;
fuzz/property tests; proof-map/organization gates). Suggestions
are never edges, never deviation, and never proof coverage;
disabling them (`suggestions = false`) changes no edge and no
deviation count (asserted in tests). The list is capped at 50 by
priority; absence beyond the cap is not absence of gaps — the
deviation and audit sections stay complete.


**Guarded fuzz/property layer** (`--fuzz-plan`, `fuzz_plan` in the
graph and summary; execution only via explicit `--run-fuzz`). The
atlas chooses *where* to attack; existing property/adversarial
harnesses do the attacking — it is not a new fuzzer. Every non-test
Rust file is a candidate with separately shown score components
(a declared triage ordering, not a bug probability): reverse
impact (depth-1 files first, depth-2 closure and proof cards on a
log scale, because the conservative closure saturates linearly),
code risk (`unsafe` textual signal + size), input surface
(parse/decode/answer/prompt token presence), harness relevance,
a facade/example penalty, and proof weakness. Proof weakness is
reported separately from code risk and is exactly the signal set
that can point at a flawed or stale proof: proof-card hash drift,
code changed while its linked Lean proof did not (hash baseline),
`sorry`/`admit` or `axiom` textual signals in a *linked* Lean
file, a missing proof card, an unchecked card (no recorded source
hash), or no linked Lean file. None of these proves a theorem
false: drift means correspondence must be re-read, an axiom may be
a declared modelling assumption, and a `sorry` may sit in a test
snapshot. A target is runnable only when a discovered existing
harness (`tests/<stem>.rs` naming proptest/adversarial/fuzz/
property, or using `proptest!`) shares a stem token with it
(scoring -> proptest_scoring); a same-crate suite with no token
relation is not claimed as coverage. Heavy/ignored measurement
suites (seed-grinding) are excluded from discovery. `--run-fuzz`
executes at most `--fuzz-limit` deduplicated commands, each
exactly `cargo test -p <crate> --test <stem> --locked`, no shell,
hard `--fuzz-timeout`; any other command in a tampered plan is
refused. Results link back to every covered target with its
proof-weakness signals and impacted proof cards. A passing bounded
run means no counterexample was found in that run — never a proof;
a failure is a counterexample/regression signal requiring triage
before any claim; timeout/unavailable is no verdict. Disabling
(`fuzz_plan = false`) changes no edge and no deviation count
(asserted in tests). Atlas tests 32/32 with this layer.

Measured on Mizan itself this round (approximate semantics, no
SCIP): 77 Rust / 52 Lean / 77 cards; inferred extraction links 0
(correctly: Mizan is not an extraction project), ambiguities 3
recorded with no edge — one 5-match pair refused for lack of a
tool fingerprint and two refused for non-unique item names;
proof-card drift 0 of 77 checked (77 matched); unsafe 0/77
files, sorry/admit 0/52, axiom declarations 0/52; baseline not
declared; unproven suggestions 19 (9 unlinked-Lean reviews, 10
gated compression reviews); deviation still 0. Atlas tests
30/30. `CodeAtlasProofs.lean` now carries 58 theorems (8 new:
unique-best uniqueness, tied-top-scores refutation, hash-drift
and drift-candidate predicates, unproven-suggestion
non-acceptance), compiled with Lean 4.36.0, exit 0, no
`sorryAx`. These prove the abstract rules, not that this
implementation realizes them; that remains an executable-test
claim.

## Honest limits

- Explicit assumptions, none presented as proven: SCIP document
  paths are stable identities; multi-definition symbols are scoped
  by a Cargo-target-root heuristic (a module compiled into both lib
  and bin targets can still be mis-scoped); approximate resolution
  assumes explicit import/qualified-path evidence and can miss
  macros, re-exports, trait dispatch and cfg paths; impact is a
  conservative file-unit closure, not exact symbol-level slicing;
  hash IDs assume no collision.  Lean proves the abstract laws in
  `CodeAtlasProofs.lean` under their stated premises; it does not
  prove this implementation realizes those models.  That
  correspondence is an executable-test claim only.
- Lean-side edges are containment + explicit proof-card
  declarations; there is no
  Lean compiler index here yet, so Lean semantic precision is below
  Rust SCIP precision.
- No git co-change / runtime-trace dimension yet; time and history
  are a reserved future layer, not faked from file timestamps.
- Macro expansion, trait/impl resolution beyond SCIP relationships,
  and data-flow slicing are not modelled; SCIP occurrences are the
  semantic ceiling of this version.
- Hash IDs are addresses for search and edit targeting, not
  certificates; equal IDs do not prove equal code.
- The atlas proves nothing about general intelligence. It transfers
  the pattern machinery to code; the measurement claim still stands
  or falls on external evidence, as everywhere in this project.

## Generalized use: any Rust + Lean 4 project

The atlas is not Mizan-layout-only. A simple `code-atlas.toml` at a
project root (or `--config PATH`) declares scope and spec:

```toml
name = "my-project"
rust = ["crates/**/*.rs"]        # default ["**/*.rs"]
lean = ["lean/**/*.lean"]        # default ["**/*.lean"]
proof_cards = ["crates/**/proof/**/*.md"]
exclude = ["target/**", ".lake/**"]
crate_order = ["core", "api"]    # declared layering; [] = none
require_proof_cards = true       # default: only if cards exist
proof_links = "both"             # cards | stem | both
proof_card_segment = "path"      # path | stem
proof_link_pairs = ["src/lib.rs -> lean/Lib.lean"]  # extraction pairs
extraction_links = "infer"   # infer | off; strong evidence only
audit_baseline = ""          # optional hash-baseline JSON path
suggestions = true           # separate unproven-suggestion section
fuzz_plan = true             # guarded fuzz/property target plan
```

With no config, discovery is layout-agnostic and no layering or
proof-card requirement is invented: undeclared specs are coverage
gaps beside the deviation score, never deviations. Crate identity
is the nearest ancestor `Cargo.toml` package; stem proof links
(`vec-methods.rs` <-> `VecMethods.lean`, unique normalized stem)
are approximate name-convention edges for card-less projects.
Extraction projects (Hax/Aeneas/SP1-style) relate Rust and Lean by
generation, not by name, so they declare `proof_link_pairs`
explicitly, or let `extraction_links = "infer"` infer them only
from strong unambiguous evidence (next section). Lean `import`
declarations are D3 declared-text edges when the module resolves to
a unique in-repo file; external or ambiguous imports emit no edge.
Gap signals (Lean `sorry`/tactic-position `admit`/`axiom`, Rust
`unsafe`, comments and strings stripped) are textual signals with
paths, never vulnerability claims. Mizan pins its exact scope in
`code-atlas.toml` at the workspace root.

Measured externally 2026-12-20 (text-only; no external code built
or indexed, so approximate semantics): AeneasVerif/aeneas
(123 Rust / 421 Lean, 100 stem links), cryspen/hax (457/272,
internal Cargo dependencies precision/recall 1.000 after fixing
workspace-external false positives measured at 0.488), and
cryspen/libcrux (705/3, dependencies 1.000/1.000). Real gaps found
were unfinished example proofs and unlinked proof libraries, not
vulnerabilities. Full report:
`research/code-atlas-generalization-20261220/README.md` in the
project repository.

Second external round, same day and same inert text-only rule,
on zk/crypto/authorization verification projects:
Verified-zkEVM/rust-lean (18 Rust / 86 Lean; no license file found
in the snapshot, so public visibility is not a license grant),
succinctlabs/sp1-lean (0 Rust / 396 Lean — the SP1 Rust constraint
code is not in that repository), Beneficial-AI-Foundation/
curve25519-dalek-lean-verify (51/244; development had moved to a
fork per its README), and hardenedlinux/cedar-poo-spec (171/397).
Discovery matched independent file walks exactly on all four;
internal Cargo dependencies were precision/recall 1.000/1.000
where any existed (rust-lean 1, cedar 19). Two accuracy defects
were found and fixed in this round: bare-word `admit` was
precision 0 on cedar (33/33 hits were a domain function, now 0),
and Lean files had no import dimension, so Lean-only impact
reached nothing (sp1-lean now resolves 1,899 in-repo import edges;
the AddChip example reaches 5 files at depth 1, 33 at depth 2).
Stem proof links were 0 on rust-lean/sp1-lean/dalek despite real
extraction relationships — the declared `proof_link_pairs` config
above is the fix, not name guessing. google/anneal was verified
by repository metadata only (1,146 Rust / 1,471 Lean, 4,771 stars
when observed); the atlas was not run on it in this round, so no
accuracy or gap claim is made for it. Full report:
`research/code-atlas-zk-20261220/README.md`.
