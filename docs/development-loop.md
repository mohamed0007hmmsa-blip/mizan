# Three-way development loop — Mohamed, Muse team, Copilot

Mohamed's revised order (2026-12-19): Muse's team researches,
builds, verifies, defends, and develops the engine. Copilot is the
final reviewer and critic only: it evaluates and attacks finished
team work, but it is not the proposer or investigator. Mohamed's
live direction overrides both.

## Roles (no echo chamber)

- **Mohamed — direction and basis.** His hypotheses and design
  identity govern: fixed ruler, every measurement task proven
  unique with a certificate, witness-first general engine,
  fresh tasks, exact verdict plus error/closeness reporting.
  His examples illustrate concepts; his live direction overrides
  both AIs.
- **Muse team — builders and measurers.** Implement, prove or
  refute in Lean, attack with tests, measure models, upload,
  verify the uploaded tree file by file, read CI for the exact
  commit. Worker claims are never evidence: the manager re-runs
  gates and re-reads numbers from files.
- **Copilot — final reviewer and critic only.** Reads the public
  repository as a stranger, attacks claims, and rates honestly after
  the team has built and verified its work. Copilot does not propose
  the design, investigate instead of the team, or set direction. Its
  agreement is not evidence; its disagreements must be answered with
  files, tests, proofs, an improvement, or an admitted limit.

## The loop, per development round

1. **Proposal packet (Muse team, under Mohamed's direction).** One page:
   problem, hypothesis, design, certificate/uniqueness argument,
   measurement-value claim, cost, risks, what would refute it.
   No packet, no build for anything that touches the ruler.
2. **Team adversarial review.** The Muse red team attacks the
   packet against the current `main` commit: bypasses, prompt
   semantics gaps, stereotypy, shortcut learning, calibration
   and fairness holes, overstated claims. Every objection is
   logged with severity.
3. **Build with gates.** Code + Lean proof/refutation +
   adversarial tests + direct Rust tests where the ruler could move.
   New families/adapters enter only through the certificate
   gate; no non-unique branch, ever.
4. **Independent verification.** Manager re-runs formatting,
   strict lint, full tests, docs, proof count and
   full Lean build; numbers are re-read from output, incidents
   disclosed.
5. **Upload and read back.** A finished proven/tested improvement is
   uploaded automatically through the Rust `publish_corrections`
   binary (`cargo run --locked -p mizan-publish-tools --bin publish_corrections --`) with an
   evidence packet (`docs/AUTO_UPLOAD.md`): proven/tested/measured/refuted
   basis, assumptions labelled and never claimed as proven, frozen
   manifest, full Lean/direct-Rust-test gate, whole-tree remote
   comparison, push from the frozen stage, exact readback, and CI for the
   exact commit. Pending or failed CI is reported as such, never as green.
6. **Copilot final review on the new commit.** Copilot criticizes
   the finished work and revisits earlier objections: fixed,
   partially fixed, or still open — with the commit named. The team
   then defends or improves with evidence. Ratings may move only on
   evidence.
7. **Measure.** Comparable batteries (same tasks/seeds/order,
   maximum thinking, no tools/internet for tested models,
   provider identity and limits labelled), per-track results,
   error-pattern analysis, old-vs-new scores. Diagnostics and
   adversarial search stay separate from the headline ruler.
8. **Record.** Loop log entry: decision, evidence, refutations,
   open limits, next packet. Claims in README/docs are updated
   in the same round or explicitly left as known debt.

## Evidence levels (every claim carries one)

- **Proven (Lean model):** theorem + premises + refutations.
- **Executable-checked:** certificate checker / tests / fuzz /
  equivalence, with counts and scope.
- **Measured:** model results with denominators, seeds, route,
  settings, uncertainty; partial samples labelled partial.
- **Designed:** architecture exists, adapter not yet admitted.
- **Hypothesis:** Mohamed's or the team's idea awaiting packet.

A claim may not borrow a higher level's language. In
particular: CI green proves repeatability, not validity;
theorem count proves nothing by itself; explosion proves task
space size, not difficulty or general intelligence; hH stays
an explicit premise until external evidence accumulates.

## Standing improvement priorities

1. **Measurement validity:** comparable multi-model batteries,
   repeatability/uncertainty, difficulty calibration bands,
   provenance-complete result rows (schema v2: certificate
   method, checker, answer domain, equivalence, task hash),
   offline re-scoring from raw records, independent reproduction.
2. **Generalization:** held-out families/combinations, matched
   cross-lingual pairs, novel symbols/alphabets, format
   invariance controls, shortcut audits that grow only when a
   concrete unmeasured shortcut is found.
3. **Capabilities:** general witness-first adapters (image,
   then 3D scene, then sandboxed Blender), gadget composition,
   interlocking dynamic laws, description language economy —
   each admitted only with its certificate checker and proof
   obligation.
4. **Trust surface:** claims/evidence registry kept current,
   download/release assets actually attached before they are
   promised, provider claims narrowed to supported protocols,
   UI run-record export.

## Questions every Copilot round must answer

- What is the strongest objection to the current claim, at this
  exact commit?
- Which number in the docs could a stranger not reproduce?
- Where could a model score well without the capability being
  measured — or fail despite having it?
- What single change would most raise measurement accuracy,
  and what evidence would prove it did?
- What should we stop doing?

Agreement without new evidence changes nothing. Disagreement
with evidence changes the plan, and the change is recorded.
