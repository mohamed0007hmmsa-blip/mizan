# Proof map — خريطة الشهادات

This directory is the machine-readable bridge between every Rust segment and
the canonical Lean corpus. It exists so a human programmer or a language
model can answer, for any file, in under a minute: *what does this segment
do, which Lean file governs it, what exactly is proven, what is only tested,
and how do I re-verify it?*

## Layout (division / filtering standard)

- Canonical theorem bodies live **once** in `../lean/` (113 files at 2026-12-24 next8 integration recount). They are
  never copied beside code; copies drift and silently become false.
- Every Rust file (100 files, 133,961 lines in the manifest at the 2026-12-24
  next8 integration recount: direct-model 27, partial-model 63,
  interface-only 10, empirical-only 0; eprocess.rs partial-model ->
  direct-model via EProcessDirect.lean and cluster_branch.rs added
  partial-model in next8, premise_sims.rs partial-model)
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

| Level | Segments | Lines | Meaning |
|---|---:|---:|---|
| `direct-model` | 24 | 22,116 | Lean closely mirrors named Rust functions; correspondence is by construction + tests, **not extraction** |
| `partial-model` | 64 | 109,594 | Lean proves governing conditions/bounds; concrete generator/RNG/parsing paths partly tested |
| `empirical-only` | 0 | 0 | Tests/fuzz/equivalence/audit only; no theorem claim |
| `interface-only` | 10 | 483 | Crate `lib.rs` boundary documentation; child modules carry cards |

No segment is `executable-proven`. There is no extraction or refinement
proof that the compiled Rust binary equals a Lean model. Claiming otherwise
is a gate failure by design. The strongest honest sentence is: *Lean proves
explicit mathematical models under stated premises; Rust correspondence is
supported by mirrored definitions, tests, equivalence and fuzz evidence, and
re-verification at admission boundaries.*

Direct-model segments (24): `engine-audit::{dif_twin,identifiability,manski,tier_b_mirrors}`,
`engine-cli::leaderboard`,
`engine-complexity::{adaptive,adversarial,diagnostic,dual_witness,error_patterns,hybrid_deviation,levels,manual_tests,unified_witness}`,
`engine-core::{blocks,helpers,program,pyrng,pyset}`, `engine-extensions::{fairness,glyph}`,
`engine-uniqueness::propagate`, `engine-verify::{scoring,verify}` — each only
for the scoped part named on its card (float/string/Nat-scaling boundaries
remain).

No empirical-only segment remains; every segment is at least
`partial-model`. Executed Rust = Lean remains 0/98: no segment
is extraction-proven.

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

## Readability debt and split order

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
4. Run `check_proof_map.py`, crate tests, equivalence checks touched, and
   `sh lean/build.sh`. No claim beyond the evidence produced.

## Proof-corpus gaps found by audit (2026-12-20)

- `#print axioms` coverage is 4,456 of 5,150 theorems (86.5%, recounted 2026-12-26
  next33 integration); about 694 theorems
  have no axiom print, so the `sorryAx` grep cannot see them. Worst:
  `RustCorrespondence` 45/172, `GrandProof` 26/123, `AttackBounds`
  11/42. Closing this needs a generated audit file printing axioms for every
  theorem plus an allowlist (`propext`, `Classical.choice`, `Quot.sound`).
- The 23 "empirical axioms" are `def ... : Prop` named unproven premises,
  not axiom declarations; INDEX wording should say so.
- Root `lean/` vs `rust/lean/`: theorem files byte-identical, only
  `INDEX.md`/`build.sh` differ and the root copies are stale. Canonical is
  `rust/lean/`; the root tree should become a generated mirror or be deleted.
- Readability metrics: median file 1,018 lines; 52 functions over 200 lines;
  0 doctests and 0 `# Examples`/`# Errors` sections; 60 `to_json`
  definitions. First low-risk split slice: extract `BigInt` + exact
  statistics (~400 lines) from `complexity.rs` behind a re-export, piloting
  directory modules + proof cards without touching mechanism logic.

## Premise registry (2026-12-21 23:16 integration)

`premise-registry.json` binds the 73 sculpting leaves to evidence
with paths relative to `rust/` (so a clone can verify them):
110 theorem links into `lean/` (GrandProof 35, DefinitionsIntegrated
22, BridgeTheory 19, TransformerProcessor 12, TransferChain 9,
DifficultyLadder 7, ReasoningVsMemorization 6 — integrated into
`../lean/` this rung with provenance headers, plus GeneralizedProof
and ExplosionCascade as import dependencies), 23 code links and
10 test links; the leaf-list source document is copied verbatim as
`sculpting-source-registry.json`. Gate:
`python3 tools/check_premise_registry.py --allow-unlinked`
(143/143 links fresh at integration; without `--allow-unlinked` it
fails by design on the 42 unlinked leaves). Binding integrity only:
it does not prove a premise true of a real model, nor Rust = Lean.
