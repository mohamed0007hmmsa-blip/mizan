# General engine architecture — witness-first, any modality

Mohamed's expanded vision (2026-12-19): Mizan is a **general
engine** that can carry huge future ideas — images, 3D, Blender
scenes, and additions nobody has named yet — without rebuilding
the ruler each time. This document is the architecture that makes
that possible, and the executable kernel that enforces it lives in
`crates/engine-extensions/src/general.rs`.

## The core insight: generate the solution with the question

For a complex future task — reconstruct this 3D scene, repair this
Blender file, complete this image under these laws — verifying a
proposed answer by brute force over the whole solution space would
need astronomical resources. Mizan never pays that price, because
it never asks a question it does not already know how to judge:

1. **Sample a latent recipe/world from a seed.** Objects, relations,
   laws, counts, transforms, colours, materials, motions — the
   hidden degrees of freedom of the task.
2. **Construct the witness with the task.** The ideal solution is
   built in the same act as the question (witness-first). The
   public task is a *projection* of the latent world: rendered
   views, stated laws, partial observations, constraints.
3. **Emit a compact certificate.** The certificate explains why the
   public constraints force exactly one acceptance class:
   reconstruction from pinned degrees of freedom, deterministic
   propagation, injective encoding, an invariant system with one
   solution, canonicalization to a forced normal form, or a
   composition of certified parts.
4. **Verify cheaply.** Checking the certificate is
   budget-bounded; near-linear time in the size of task +
   witness + certificate is the design target enforced by a
   step ceiling, not proven for every future checker. It never
   searches the answer space. Generation is cheap, verification is
   cheap, and only the *tested model's* inference is expensive —
   which is exactly the asymmetry a measurement engine wants.
5. **Admit or refuse, no exceptions.** A task whose certificate
   does not prove witness satisfaction, uniqueness of the
   acceptance class, prompt binding and encoding faithfulness is
   not a Mizan measurement task. It is rejected loudly or its seed
   is replaced. There is no non-unique branch.

The asymmetry is the same one cryptography uses: constructing and
checking are cheap, solving from the public projection is the hard
part being measured. Fresh seeds make memorising specific task instances useless;
schema-level learning is part of what is measured and is not
refuted by freshness alone; the
certificate makes judging exact without a human or model judge.

## Honest boundaries (what witness-first does not magically do)

- **A witness alone is not uniqueness.** Knowing one solution does
  not prove no second solution exists. Uniqueness is a separate
  certificate obligation: the public constraints must *force* the
  witness's acceptance class. Task design therefore pins degrees
  of freedom by construction (anchors, counts, relations,
  invariants) instead of hoping a solver can check uniqueness
  afterwards.
- **A hash/commitment is not uniqueness.** Fingerprints bind a
  certificate to a prompt and a record to a run; they prove
  nothing about how many solutions exist.
- **A many-to-one renderer can destroy uniqueness.** One rendered
  view of a 3D scene usually fits many scenes. Either the public
  projection must carry enough views/constraints to force one
  scene, or the acceptance equivalence must honestly identify the
  scenes the projection cannot distinguish. The kernel calls this
  *encoding faithfulness* and requires it explicitly.
- **Approximate similarity is not a verdict.** Perceptual image
  distance, Chamfer distance between meshes, render similarity —
  all useful *diagnostics*. The verdict stays exact: 1 iff the
  canonicalized answer lies in the unique acceptance class.
- **External tools are adapters, not oracles.** Blender can render
  and execute; it cannot certify. Its output is canonicalized and
  checked by Mizan's own checker, under pinned versions and
  sandbox limits.

## Layers

```text
┌─────────────────────────────────────────────────────────────┐
│ Measurement design: batteries, tracks, adaptive difficulty, │
│ weakness diagnosis, adversarial search, leaderboards        │
├─────────────────────────────────────────────────────────────┤
│ Domain adapters (one per idea/modality):                    │
│ text · grid · noise · relational · mosaic · image · 3D ·    │
│ Blender scene · audio · video · interactive · future …      │
│ each owns: latent recipe, witness construction, public      │
│ rendering, canonical answer form, equivalence, certificate  │
│ checker, diagnostics                                        │
├─────────────────────────────────────────────────────────────┤
│ General kernel (general.rs): admission gate, cheap-         │
│ verification budget, prompt/certificate binding, declared   │
│ answer domain + equivalence, exact verdict discipline,      │
│ composition of certificates                                 │
├─────────────────────────────────────────────────────────────┤
│ Deterministic substrate: seeded RNG streams, canonical      │
│ serialization, content fingerprints, resource quotas,       │
│ sandboxed external-tool execution (pinned versions)         │
└─────────────────────────────────────────────────────────────┘
```

The kernel is modality-agnostic. Text and grids are simply the
first adapters; nothing in admission, budgeting, binding or
verdict discipline knows what a cell or a word is.

## The adapter contract

A future idea mounts by implementing `DomainAdapter`:

- `generate(seed, params) -> GeneratedBundle` — witness-first,
  deterministic; returns the public task and the private
  witness+certificate bundle separately.
- `verify_certificate(public, private) -> CertificateReport` —
  cheap, search-free; establishes witness satisfaction, unique
  acceptance class, prompt binding, encoding faithfulness, and
  accounts its own step cost.
- `canonicalize_answer(answer)` — map a submitted artifact into
  the declared answer domain's normal form, or reject loudly.
- `score(public, private, canonical)` — verdict 1 iff the answer
  is in the witness's acceptance class; diagnostics alongside.
- `uniqueness_obligation()` — the stated proof obligation, with
  its Lean file / certificate mechanism named.
- `budget()` — size and step ceilings; answer-space search is
  refused by construction.

Kernel admission (`admit_generated` / `admit_bundle`) then checks
identity, modality, declared domain/equivalence, witness leak,
budgets, every certificate obligation, step ceiling, and that the
witness itself canonicalizes and scores exactly 1/1/1. A forged
or transplanted certificate, an unfaithful renderer, or an
expensive/searching checker is refused with the violation named.

## Modality designs

### Images

Latent scene graph (shapes, text, symbols, relations, laws) →
rendered prompt image + stated constraints → witness is the scene
graph and/or canonical raster. Answers may be SVG/scene JSON
(preferred: exact canonical form) or raster in a declared size
and colour space. Uniqueness is forced by pinning every scene
degree of freedom in the prompt constraints; the certificate
reconstructs the scene and re-renders deterministically.
Diagnostics: per-object/per-region agreement, pixel error.
Verdict: canonical scene equality (or exact raster equality when
the domain is raster). Lossy formats and perceptual hashes never
decide the verdict.

### 3D scenes

Latent scene (objects, geometry, materials, relations, symmetry,
counts) → public projection: multiple rendered views and/or
sections, dimensions and laws → witness scene in canonical form
(scene JSON / glTF / voxel grid). Equivalence is declared
explicitly, e.g. up to rigid transform, or exact placement.
Certificate: reconstruction from pinned parameters + invariant
checks (counts, adjacency, dimensions, symmetry orbits).
Diagnostics: object-level matching, geometric distances.
A single ambiguous view is not a task until constraints or the
equivalence make it one.

### Blender tasks

Blender is an execution/rendering adapter behind a sandbox:
pinned version, no network, CPU/memory/time quotas, restricted
script surface (whitelisted API subset, no arbitrary file or
process access). The model answers with a restricted Blender
Python script or a canonical scene description; Mizan executes
it in the sandbox, extracts the resulting scene into canonical
form, and judges that — never the opaque `.blend` bytes, whose
metadata and ordering are not a stable identity. Generation is
witness-first as always: latent scene → rendered views + laws →
witness scene/script → reconstruction certificate. Determinism
is verified by re-execution; a nondeterministic adapter version
cannot enter measurement.

### Audio, video, interactive

Same shape: latent event/motion/policy recipe → public artifact
or environment → witness trace → certificate (injective encoding,
forced propagation over states, invariant system, composition).
Interactive tasks declare the whole trajectory as the answer
domain; uniqueness must hold for the trajectory, not one step.

## Composition: huge ideas from certified parts

Certificates compose. A task built as product, sequence or
nesting of certified sub-tasks is unique because every component
is (`CertificateReport::compose`: all obligations, additive
cost). This is how complexity grows without new proof machinery
each time: interlocking laws, nested requests, multi-modal
compositions (draw the scene, describe it, repair it in Blender)
are compositions of adapters over one latent world, with the
whole composition verified as one task. Diversity and explosion
arguments then apply at the recipe level: independent latent
axes multiply the task space, canonical equivalence prevents
counting relabelings as new tasks, and distribution metrics check
the sampler actually reaches the space.

## Provenance and reproducibility

Every admitted task carries binding fingerprints for the public
task and for witness+certificate+checker; every result row should
carry family, seed, parameters, certificate kind, checker
version, scoring profile and engine version. A result that cannot
be re-derived from its record is not published. Private material
(seed, witness, certificate) never enters the prompt.

## Migration path (no ruler change)

1. **Now:** general kernel + this architecture; existing text/grid
   families keep their current certified paths unchanged.
2. **Wrap:** express existing extensions through the same
   admission vocabulary (domain, equivalence, certificate kind,
   budget) so all tracks report one provenance shape.
3. **First new modality:** image adapter over a latent scene
   graph with SVG/scene-JSON answers — no external tool needed.
4. **3D adapter:** canonical scene JSON + deterministic software
   rendering of views; equivalence and invariants first.
5. **Blender adapter:** sandboxed restricted-script execution
   extracting canonical scenes, only after determinism and quota
   tests pass; Blender never becomes a runtime requirement for
   the core engine.
6. **Each step:** Lean obligation for the new certificate kind,
   adversarial certificate tests (forged, transplanted, mutated,
   many-to-one renderer), registry validation, per-track
   reporting. A modality enters headline measurement only when
   its certificate passes the same gate as every other task.

## What this architecture refuses

- Tasks judged by a model, a human, or a similarity threshold.
- Uniqueness by assertion, flag, hash, or finite mutation probes
  alone where a real certificate is required.
- Brute-force verification as the admission path for complex
  tasks — if checking needs search, the task design is wrong.
- Opaque binary identity (`.blend` bytes, lossy image bytes) as
  the definition of correctness.
- A parallel non-unique branch. Future ideas are welcome exactly
  insofar as they can be made witness-first and certifiable;
  that constraint is the engine's identity, not a limitation to
  route around.
