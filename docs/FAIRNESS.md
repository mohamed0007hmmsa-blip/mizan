# Fairness architecture (2026-12-21)

Mohamed's order: not per-family wording patches — one mechanism
every present and future family inherits, so adding or modifying
a test cannot silently make it unfair. Root incident: the nested
prompt never forbade blank lines / leading space, yet the
byte-exact verdict zeroed 2 content-perfect Sol replies.

## Mechanism (extension registry)

Single source of truth: `fairness::TaskSpec` — family, public
rule text, ideal, and a `FormatSpec` derived mechanically from
the ideal's own shape (line count incl. blank separators, header
lines, tokens per line, skeleton). From that one spec the engine
derives the model-visible prompt (exact answer-form block with
canonical skeleton + declared equivalence, prepended to the
rules), the equivalence class, and the fairness certificate.

Declared whitespace equivalence (`WhitespaceEquivalence`, trait
method, stated in every issued prompt):
- `DropBlankLines` (default): blank lines / edge whitespace are
  a form defect (form capped 0.99), never a verdict zero.
- `CollapseBlankLines` (chained-nested-v5): blank lines are the
  stated layer separators; extra blanks collapse, a missing or
  added separator is an error.
- `ExactStated`: only when exact whitespace is part of the
  stated task; gate then expects whitespace variants rejected.

Generic gate (`fairness::fairness_gate`) runs inside
`Registry::certified_generate_inner` and `certify_task` for
every family: prompt states the derived format, removing the
block is detected, ideal scores exact, whitespace variants
behave as declared, extra explanation / reordered lines /
mutated headers / doubled separators lose verdict 1 unless in
the declared acceptance class. Issued tasks carry
`fairness_certificate` metadata; scoring recomputes and
compares it — forged/stale certificates are refused. No
certificate, no issuance. A new family registers through the
same trait/registry and inherits gate + attacks with no
per-family code; `every_registered_family_passes_fairness_fuzz`
enumerates the registry automatically.

Proof: `lean/FairnessArchitecture.lean` (36 theorems, compile
exit 0, zero sorryAx): spec-derived prompt/scorer/equivalence
satisfying the contract ⇒ equivalent answers equal verdict, no
hidden constraint moves the verdict, exactly one equivalence
class passes; refutations for hidden constraint, hand-diverged
prompt, unstated whitespace-exactness. Boundary: the gate
proves declared-spec correspondence and attacked-variant
behaviour; that public rules semantically determine the ideal
remains each family's uniqueness certificate, and English
unambiguity is not proven.

## Migration status (honest counts)

Fairness-certified (registry gate + certificate): 13/13 registered
extension families — noise-channel, mixed-language,
glyph-drawing, noise-distort-letter, crosslingual-invariance,
relational-rules, nested-attack, mosaic, chained-nested-v5, and
the redesigned language branches noise-channel-v2,
mixed-language-v2, crosslingual-invariance-v2,
noise-distort-letter-v2 (2026-12-21 22:16 rung; diagnostic,
headline=false, shortcut-gated; old language families keep their
names/scores and stay labelled not-gated).

Answer-form block language (same rung): the derived block is
rendered in the task language declared in metadata
(`answer_form_language`): Arabic/German for crosslingual-v2
query-language tasks, all three languages for mixed-language-v2,
English otherwise (byte-identical to the original block). Branch
prompt bodies state no format rules; the derived block is the
only format statement.

Form-block + declared equivalence added, not yet under the
registry certificate: core WRITE word/symbol prompts and scorer
(blank/edge whitespace = form defect), custom semantic scorer,
READ prompts (Python + Rust at that date; the Python engine was
since deleted; scorer already whitespace-tolerant).

Not yet migrated — excluded from fairness-certified headline
claims until they mount the same contract: semantic, axes,
compositional scorers/prompts; Python engine families other
than READ prompt (historical: that engine was since deleted). Their strictness was audited; migration is
the next rung, not silently claimed done.

## Evidence

- Sol re-score (historical untouched):
  `rust/runs/sol-all-branches-rescored-whitespace-20261221.jsonl`
  — 216 rows, exactly 2 verdict changes (nested-attack-13/-19,
  0→1 exact_whitespace_variant); nested strict 0/24 → 2/24,
  every other branch unchanged.
- Fuzz (durable corpus + report):
  `~/workspace/mizan-fairness-fuzz-20261221/rust-fuzz/` — 851 CLI
  cases, 9/9 families, whitespace equivalence 35/35 per variant,
  extra-text/header/garbage rejected 35/35; 2 stack-overflow
  crashes on deep-nested JSON found and fixed (depth guard 128);
  core/custom blank-line inconsistency found and fixed above;
  crates 8/10 completed exit 0 (357 passed, 0 failed),
  engine-cli/engine-complexity timeout-partial under contention,
  listed not skipped silently.

## Gap fixes (2026-12-22, Mohamed's order: fix immediately)

The 12-conditions audit found five gaps; all five are closed
in code with regression attack tests:

1. Certification accepted a task with the answer-form block
   and fairness certificate removed (257/257). Now the
   certificate is mandatory and must match recomputation, and
   the prompt must equal the spec-rendered prompt exactly.
2. The answer skeleton printed any all-caps ideal line
   literally, leaking relational plan lines (`R 1 2`;
   256/1020 nested lines). Now only declared structural
   headers (`BOARD`, `LAYER k`) print literally; every
   content line is `<line: N token(s)>`.
3. The default seed stream (`seed_start=1`, sequential) made
   batteries publicly reproducible before the run. Headline
   mode (core battery profile `headline:true`; extension CLI
   `--headline`) requires a secret `seed_start >= 2^63`
   supplied out-of-band, a mandatory seen-set file, and
   strict distinctness; slot seeds derive by SHA-256 from the
   secret, and the output carries a hash commitment (publish
   before, verify after reveal) plus a manifest-only canary
   that never appears in a prompt. Diagnostic batteries keep
   the historical stream, labelled `headline:false`.
4. Four ungated branches (noise-channel, mixed-language,
   noise-distort-letter, crosslingual-invariance) passed
   acceptance. They are now issued `headline=false` with the
   not-gated label on the task, certification refuses them
   without the label, and headline batteries refuse them and
   the three partially-gated families
   (semantic/compositional/custom) outright.
5. Provider failures were scored as model zeros (7 Sol
   wave-2 rows, 3.76pp swing). Locked attrition rule, decided
   before data: declared failed/error finish or empty reply
   with no positive usage is provider no-data; an empty reply
   with positive usage is a genuine model zero. The
   leaderboard refuses provider-failed rows carrying a
   verdict and any id with both an error row and a scored
   row (one final row per id).
