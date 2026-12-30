# Proof map — خريطة الشهادات

This directory is the machine-readable bridge between every Rust segment and
the canonical Lean corpus. It exists so a human programmer or a language
model can answer, for any file, in under a minute: *what does this segment
do, which Lean file governs it, what exactly is proven, what is only tested,
and how do I re-verify it?*

## Layout (division / filtering standard)

- Canonical theorem bodies live **once** in `../lean/` (163 files,
  6,043 theorems, 116,457 lines, 5,218 `#print axioms` lines at the
  2026-12-29 recount; `lean/count.sh`). They are never copied beside
  code; copies drift and silently become false.
- Every Rust file (238 files / 238 manifest entries at 2026-12-29,
  after mapping the last 2 unmapped files
  `atlas_fragment12.rs` and `atlas_depth16_targets.rs`, both
  empirical-only; 13 pre-existing entries still carry stale
  hash/lines from source growth since their classification and are
  named by the gate, not silently refreshed here)
  has one adjacent certificate card mirroring its path:
  `crates/<crate>/proof/<same relative path>.md`.
  Example: `crates/engine-verify/src/scoring.rs` →
  `crates/engine-verify/proof/src/scoring.md`.
- `proof-map.json` is the single manifest: source, card, crate, lines,
  SHA-256 at classification, correspondence level, Lean files, covered
  capability, explicit gap, and re-verification commands.
- The Rust `check_proof_map` bin (`crates/mizan-gates-a`) is the gate (formerly `tools/check_proof_map.py`, archived 2026-12-26). It fails when a Rust file has
  no card, a card is orphaned/stale, a Lean file is missing, a level is
  unknown, a forbidden executable-proof claim appears, or a source hash
  changed since classification. Changing code therefore forces re-reading
  and reclassifying its segment before the gate passes again.

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map            # gate
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards   # regenerate cards after review
```

## Correspondence levels (honest filtering)

| Level | Segments | Manifest lines | Meaning |
|---|---:|---:|---|
| `direct-model` | 38 | 25,576 | Lean closely mirrors named Rust functions; correspondence is by construction + tests, **not extraction** |
| `partial-model` | 55 | 135,639 | Lean proves governing conditions/bounds; concrete generator/RNG/parsing paths partly tested |
| `bounded-formal` | 24 | 60,306 | Bounded harness/model evidence; rerun required |
| `empirical-only` | 49 | 95,830 | Tests/fuzz/equivalence/audit only; no theorem claim |
| `interface-only` | 72 | 43,457 | Boundary/documentation segment; child modules carry cards |

Counts are manifest entries at 2026-12-29 (238 total); manifest
lines are lines at each entry's classification, and 13 entries are
stale against grown sources (gate-named), so the line column is
not a current Rust line total. The manifest itself is the source
for which segments sit at which level; any list copied here would
drift. No segment is `executable-proven`. There is no extraction
or refinement proof that the compiled Rust binary equals a Lean
model. Claiming otherwise is a gate failure by design. The
strongest honest sentence is: *Lean proves explicit mathematical
models under stated premises; Rust correspondence is supported by
mirrored definitions, tests, equivalence and fuzz evidence, and
re-verification at admission boundaries.* Executed Rust = Lean
remains 0/238 segments. Headline pass 0/11, fail 11/11, refused;
sculpting 28/73; conditions 0/12.

## Theory layer

25 Lean files govern what scores *mean* or compose other proofs
(`Foundation`, `Master`, `RedCounterexamples`, `Bridge`,
`AuditConditional`, `BundleJoint`, `CappedScores`, `GeneralTheorems`,
`Identification`, `NecessaryGate`, `Dominance`, `Fluctuation`,
`MemorizationCollapse`, `FinalTraining`, `GeneralTrainingNecessity`,
`SymbolLanguage`, `AttackBounds`, `UnboundedEngine`, `EngineVerification`,
`EvaluationSoundness`, `UniqueAdmission`, `CodeCertificate`,
`ConditionalIdentification`, `FairnessArchitecture`). They are
listed in the manifest as `theory_lean_files`; they are not owned by one
Rust segment and must not be read as code proofs. In particular no file
proves performance *is* general intelligence: premise hH is named and shown
irreducible in `Identification.lean`.

## How to read a segment (humans and models)

1. Read the crate `lib.rs` header: responsibility, dependencies, must-not,
   trust boundary.
2. Read the segment's adjacent proof card: level, Lean files, gap.
3. Read the named Lean file header and `../lean/INDEX.md` row: premises and
   refutations are part of the claim.
4. Read the Rust module header, then public types, then tests at the tail.
5. Re-verify with the card's commands; report actual output, not intent.

## Readability debt and split order (dated snapshot, 2026-12-24 recount; sizes since grown)

23 segments are ≥1,500 lines; 11 files ≥3,000 lines hold 41.8% of the
workspace. Splitting must be behavior-preserving (move-only, same public
paths via re-exports, full test + equivalence gate after each file), in this
seam quality, not raw size: complexity mechanisms (numbered 1-7 in its
header), then `custom` (parse/validate/generate/verify), `axes`, `mosaic`
mechanisms, `drawing` families, `relational`/`battery`/`shortcut_gate`.
Largest first would start with the riskiest file. Sizes: `complexity.rs`
(6,189), `custom.rs` (4,620), `axes.rs` (4,537),
`mosaic.rs` (4,386), `drawing.rs` (4,339), `relational.rs` (3,769),
`uniqueness.rs` (3,545), `compositional.rs` (3,355), `semantic.rs` (3,269),
`battery.rs` (3,219), `shortcut_gate.rs` (3,174). Each split creates new
segments, so each needs new cards and manifest rows in the same change —
the gate enforces this. Lean mirrors the debt (`RedCounterexamples.lean`
12,776 lines; `RustCorrespondence.lean` 3,339); split by family with
`Master.lean` imports preserved and `lean/count.sh` kept exact.

## Adding or changing a segment

1. Write code + tests; state exact conditions and limits in docs.
2. Add/adjust the Lean model first if a new capability is claimed; keep a
   refutation beside every positive claim.
3. Add the manifest row with honest level and gap; regenerate cards.
4. Run `cargo run --locked -p mizan-gates-a --bin check_proof_map`, crate tests, equivalence checks touched, and
   `sh lean/build.sh`. No claim beyond the evidence produced.

## Proof-corpus gaps (audit 2026-12-20; counts updated 2026-12-29)

- `#print axioms` lines are 5,218 against 6,043 theorems
  (2026-12-29 recount), so the in-file `sorryAx` grep alone cannot
  see every theorem; the axiom gate
  (`check_axiom_gate`, wired in CI) prints axioms for every
  extracted declaration against its allowlist. That gate, not the
  grep, is the coverage claim.
- The 23 "empirical axioms" are `def ... : Prop` named unproven
  premises, not axiom declarations; `lean/INDEX.md` now says so
  (2026-12-29).
- `native_decide` is 47 tactics in 4 files, ratcheted exact by
  `lean/check_no_native_decide.sh` (2026-12-29).
- Readability metrics below the dated snapshot heading above are
  history; recount before quoting them.

## Premise registry (2026-12-21 23:16 integration)

`premise-registry.json` binds the 73 sculpting leaves to evidence
with paths relative to `rust/` (so a clone can verify them):
110 theorem links into `lean/` (GrandProof 35, DefinitionsIntegrated
22, BridgeTheory 19, TransformerProcessor 12, TransferChain 9,
DifficultyLadder 7, ReasoningVsMemorization 6 — integrated into
`../lean/` this rung with provenance headers, plus GeneralizedProof
and ExplosionCascade as import dependencies), 23 code links and
10 test links; the leaf-list source document is copied verbatim as
`sculpting-source-registry.json`. Gate (current):
`cargo run --locked -p gates-b --bin check_premise_registry -- --root . --allow-unlinked --allow-stale-hash`
(at integration 143/143 links were fresh; without `--allow-unlinked` it
fails by design on the unlinked leaves). Binding integrity only:
it does not prove a premise true of a real model, nor Rust = Lean.

## Atlas self-binding (2026-12-27, integrated in the product; 36/36 since 2026-12-28 rung10)

Atlas binds itself: 36 named segments (denominator lock v2,
rung10 expansion 2026-12-28: the 33 segments of crate
`mizan-atlas-tools`, the two `reproduce_atlas` segments in
`mizan-small-tools` (items 34-35), and the gate segment
`crates/mizan-gates-a/src/bin/check_atlas_selfbind.rs` itself
(item 36 of 36), bound to the same standard). Declared residual:
`outside_denominator` lists the 11 other `mizan-gates-a` segments,
and every segment of every other crate is outside this denominator
by declaration (36 named segments only, of 234 proof-map entries).
The 36 each link `lean/AtlasSelfBind.lean` in `proof-map.json`, at
their existing correspondence levels — the binding does not
upgrade any level. Bound per segment: source and proof-card
SHA-256, level, proof-map Lean link, contract text (hash-bound),
extracted items under the declared syntactic scope in the
registry (1326 fn of 1651 items; 0 of 36 segments without extracted
items), and a deterministic explanation listing every extracted
item. Behavioral obligations (obligations lock v3, 2026-12-28):
266 registered executable obligations (at least 260 total, at least
4 per segment, at least 8 in each segment with at least 50 extracted
fn; distinct body-named target fn 138 of 1326, floor 130,
naming-inflation guard), each with a named planted fault,
gate-enforced floors. Artifacts: `atlas-selfbind-registry.json`,
`ATLAS-SELFBIND-EXPLANATION.md`, `../lean/AtlasSelfBind.lean`
(59 theorems, all printing no axioms), plus the append-only local
hash-chain anchor `atlas-anchor.json` (strict schema: unknown or
duplicate fields refuse) outside the `--write`
regeneration path. Gate, wired in CI traceability, fail-closed on
drift:

```sh
cargo run --locked -p mizan-gates-a --bin check_atlas_selfbind          # verify
cargo run --locked -p mizan-gates-a --bin check_atlas_selfbind -- --anchor-check
cargo run --locked -p mizan-gates-a --bin check_atlas_selfbind -- --write  # regenerate after review
```

Scope, inseparable from the counts: model-level binding plus
sampled behavioral obligations plus local anchor only. It does
not prove the Rust code correct, does not prove Rust = Lean
execution equivalence, and is not completeness over the 1326
extracted fn. The anchor detects a coordinated rewrite of the
bound set while the anchor file is intact; rewriting the anchor
file too is detected only once an anchor root is published
outside the repo, pending Mohamed's decision (no key generated in
his identity).
