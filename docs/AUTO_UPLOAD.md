# Automatic upload of corrections

Standing rule (Mohamed, 2026-12-20): when a team finishes an improvement,
its **proven/tested improvement is uploaded automatically** through a safe
mechanism — never a blind push, never an assumption uploaded as if it were
a result, and never a finished correction left sitting only in the local
copy while GitHub shows the old text. Everything is measured by the Lean 4
ruler: Lean proof for proof claims, executable tests/equivalence for
executable claims, and every assumption labelled as an assumption.

## The mechanism

One command, from the repository root:

```sh
cargo run --locked -p mizan-publish-tools --bin publish_corrections -- \
  --evidence research/publish-evidence.json \
  --message "Publish verified corrections"
```

The Rust `publish_corrections` binary (crate `mizan-publish-tools`,
converted from the former `tools/publish_corrections.py`) then, in order:

1. **Manifest.** Lists every publishable file. Deliberate exclusions are
   named in its output: build output (`target/`, `target-tmp/`,
   `__pycache__/`, `.olean-out/`), generated Code Atlas data
   (`tools/code-atlas/out/`, reproducible), sync records, and
   `.github/workflows/release.yml` — the GitHub connector cannot write
   workflow files, so that file stays local and no release archive is
   claimed as published until it exists on GitHub with checksums.
2. **Evidence gate.** Validates the packet named by `--evidence` against
   the frozen manifest (schema below). The improvement's basis must be
   proven, tested, measured, or refuted claims. A proven claim must cite
   Lean theorems that exist and carry `#print axioms`, and every premise
   of a proven claim must be listed as a labelled assumption. Assumptions
   and hypotheses must be labelled where readers will see them and must
   never be claimed as proven or used as the upload's basis.
3. **Freeze and gate.** Copies the manifest to a frozen stage and runs
   the full local gate there: `cargo fmt --check`, Clippy with warnings
   denied, the workspace tests, `cargo doc` with warnings denied, the
   proof-map gate, the organization ratchet, the Code Atlas tests, this
   tool's own tests, the Lean counter, and the full Lean build (which fails
   on any `sorryAx`). The Python reference and its equivalence batteries
   were deleted; direct Rust tests are part of the gate, not an
   optional extra, and
   `--skip-gates` is rejected. If the live tree changed while the gate
   ran, the run stops and must be rerun.
4. **Secret, stale-claim, and license check.** A secret-pattern hit, a
   refuted stale wording (incident 2026-12-20: the refuted sole-external-crate wording
   survived in nine crate READMEs after the root-docs correction was
   reported complete; the scanner now rejects that and sibling
   wordings anywhere in the manifest, whitespace-normalised), a
   non-UTF-8
   file, or a `LICENSE` that does not state the Apache License stops
   the run before any write. Mizan is Apache-2.0 only; an external
   component's `MIT OR Apache-2.0` note describes that component, not
   Mizan.
5. **Remote comparison.** Reads the branch head and the whole remote
   tree through the GitHub connector and compares git blob hashes file
   by file: matched, differing, missing, extra. The evidence packet's
   `file_patterns` must cover every differing/missing file. Extra remote
   files stop the run, because a snapshot push cannot delete; they are
   reconciled explicitly, never silently left or overwritten.
6. **Bounded push from the frozen stage.** Re-checks that the remote
   head and the live tree have not moved, then pushes only
   differing/missing files, from the frozen copy the gate verified, in
   chunks of at most 512 KiB raw bytes (a single larger file goes
   alone). The cap is set by the MCP request-body limit, not the
   connector CLI bound: on 2026-12-21 a single 6,672,684-byte chunk
   was rejected with HTTP 413 and nothing was written (incident
   `push-chunk-mcp-body-limit`). The connector write still
   asks for its normal approval; the tool does not bypass it. A lock
   file prevents two publish runs racing each other.
7. **Sync record.** Only a provider-confirmed commit SHA advances the
   adjacent sync record, atomically. A failed or unconfirmed write
   advances nothing and must be reconciled before retrying.
8. **Readback.** Reads the whole remote tree again at the pushed commit
   and requires an exact match — matched N/N, differing 0, missing 0,
   extra 0 — before printing success.
9. **CI.** Polls GitHub Actions for the exact pushed commit. Anything
   other than a successful conclusion fails the run's success claim.
   Local gate success is never reported as CI green, and
   `--no-check-ci` is rejected when publishing.

`--check-only` runs the manifest, evidence validation, gates, and remote
comparison without pushing. Publishing without `--evidence` is rejected.

## Evidence packet

The packet is a JSON file inside the source tree, so it is frozen,
published, and read back with the improvement it authorises:

```json
{
  "schema_version": 1,
  "improvement": "What improved, in one sentence",
  "basis_claim_ids": ["proved-claim", "tested-claim"],
  "claims": [
    {
      "id": "proved-claim",
      "text": "Exact claim, with its conditions",
      "status": "proven",
      "lean_refs": [{"file": "lean/Example.lean", "theorem": "example_holds"}],
      "premises": ["An explicitly labelled premise."]
    },
    {
      "id": "tested-claim",
      "text": "Exact executable claim",
      "status": "tested",
      "evidence_refs": [{"path": "crates/engine-verify/tests/proptest_scoring.rs",
                         "result": "passed in the full gate"}]
    },
    {
      "id": "bridge",
      "text": "An explicitly labelled premise.",
      "status": "assumption",
      "claimed_as_proven": false,
      "label": "Assumption: an explicitly labelled premise.",
      "labelled_in": ["README.md"]
    }
  ],
  "assumptions": [
    {
      "text": "An explicitly labelled premise.",
      "claimed_as_proven": false,
      "label": "Assumption: an explicitly labelled premise.",
      "labelled_in": ["README.md"]
    }
  ],
  "refutations_attempted": ["Counterexample or shortcut attempt and outcome"],
  "file_patterns": ["README.md", "lean/*.lean", "crates/*/src/*.rs"]
}
```

Measured claims additionally require `denominator`, `settings`, and an
`integrity_seal` object naming a seal file produced by
`cargo run --locked -p mizan-seal-incident --bin integrity_seal --` plus its `seal_sha256`. The gate recomputes
every sealed digest against the frozen manifest: battery file and
per-task seed/spec/prompt digests, every `lean/*.lean` file plus
`lean-toolchain`, raw run files with per-row/per-reply digests, the
report, and the README results section, each combined into a
domain-separated Merkle root. Any difference from the sealed
originals rejects publication. Seals chain by hash; a same-run reseal
may move only the published-results root, never the task, ruler, or
raw-record roots. The seal is tamper-evident only, not a freshness proof:
a `freshness_claim` is rejected unless it records a salted pre-run
commitment anchored outside this repository (RFC 3161, transparency
log, or public commit before the calls) and revealed afterwards. A
local-clock timestamp and hashes of small public seeds prove neither
time nor absence from training data.
Refuted claims cite Lean or executable evidence like tested claims. The
packet does not prove anything by itself; it makes the claim boundary
machine-checkable, while the Lean build, direct Rust tests, readback,
and CI supply the evidence.

## What "automatic" means here

The mechanism removes the manual steps and the stale-local-copy failure
mode: a finished proven/tested improvement is published by running one
command, and the command refuses to publish anything unverified,
assumption-based, divergent, or partial. It does not remove the
connector's write approval, and it does not watch the filesystem and push
half-finished edits: an improvement is uploaded when it is complete, its
evidence packet passes, and the full Lean/direct-Rust-test gate passes,
which is the earliest moment uploading it is honest.

## Comprehensive audit protocol (permanent, 2026-12-20)

Incident: a correction was reported complete because local and remote
trees matched file by file, while the refuted wording still lived in
files the correction never opened.  File match proves transfer, not
completeness.  Permanent rules, enforced in code:

1. **Line-by-line claim audit, blocking.** `cargo run --locked -p gates-b --bin audit_claims -- --source .`
   (Rust binary in `gates-b`, converted from `tools/audit_claims.py`)
   inventories every publishable file, scans every line, and blocks
   the publish on any refuted wording, any statistic claim in a
   current-facing file that contradicts facts computed from the code,
   and any unqualified absolute claim.  Dated/historical records are
   reported separately with their denominator, never silently passed
   and never rewritten.  It runs before any write and again inside
   the frozen gate.
2. **No completeness by diff alone.** The evidence packet must carry
   `content_verification` (method, files/lines scanned, zero blocking
   contradictions, file patterns covering every changed file); the
   gate rejects a packet without it, however exact the diff is.
   Success additionally requires exact readback and CI on the pushed
   commit.
3. **Single source of truth for numbers.** `docs/FACTS.json` is
   generated from the code by
   `cargo run --locked -p gates-b --bin audit_claims -- --source . --write-facts docs/FACTS.json`
   (crate/Rust/Lean file, line, theorem, function and inline-test
   counts; direct external dependencies; lockfile packages; licence).
   The audit fails if the stored facts disagree with the code, so
   documentation numbers are verified programmatically, not trusted
   as hand-written.
4. **Honest limit.** The audit is a programmatic scan of every line
   for the checked claim classes, not a human semantic reading of
   every sentence.  Its denominator (files and lines scanned) is
   printed on every run.

## Incident-memory protocol (permanent, 2026-12-20)

Old errors are prevented by programmed controls, not by remembering
harder. `docs/INCIDENT_REGISTRY.json` records 27 incidents with
triggers, controls, residual risk and completion rules; every
incident carries at least one machine-checkable control. Every
evidence packet must carry `incident_review` validated by
`cargo run --locked -p mizan-seal-incident --bin incident_protocol --`: registry hash, owner and a different
independent verifier, inferred relevant incidents all reviewed, every
relevant control passing with evidenced path, and a completion claim
whose scope does not exceed its checked denominator. The publish gate
runs the incident-protocol tests and registry check inside the frozen
stage. See `docs/INCIDENT_PROTOCOL.md`.
