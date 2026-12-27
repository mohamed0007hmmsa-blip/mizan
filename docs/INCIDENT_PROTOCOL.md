# Incident-memory protocol: never fall into the same error twice

Standing rule (Mohamed, 2026-12-20): review the old conversation and
incident records, extract what prevents repeating an error, and
**program** it — a complex protocol that forces the required form, so
nobody can say "reviewed" when the review was insufficient. The
project advances by gates, not by remembering harder.

## The machine memory

`docs/INCIDENT_REGISTRY.json` is the canonical registry: 27 incidents
extracted from the project record (mock-data contamination, phantom
provider scores, worker overwrite, stale-engine results, TASK/SEED
leak recurrence, prompt–rules contradiction, permuted-prompt scoring
inversion, unfair partial samples, wrong effort/relay identity, stale
wording surviving a correction, diff-match completeness fallacy,
release claims ahead of assets, empty-means-zero, forged certificate
flags, scorer ignoring extra ink, duplicate/colliding tasks, claims
outrunning kill criteria, proof-count/axiom drift, parallel stale
snapshots, atlas identity/approximate edges, unsafe cache/stale
fingerprint, vague worker-summary numbers, silent stopping,
seed-grinding/lock overclaim, in-agent contamination, staging
symlink write-through, push chunk MCP body limit).

Every incident records: what happened, root cause, triggers (file
globs and/or claim types), controls, residual risk, and the completion
rule. Every incident must carry at least one **machine-checkable**
control (`automated_gate` or `regression_test`) with evidence paths
that exist in the manifest. A checklist-only incident is rejected by
the registry validator — that is exactly how errors repeat.

## The forced form

The Rust `incident_protocol` binary
(`cargo run --locked -p mizan-seal-incident --bin incident_protocol --`) validates the registry and any packet's
`incident_review`. Publication (evidence validation in the
`mizan-publish-tools` crate, run through `publish_corrections`) rejects
a packet without it. The review must state:

- the registry SHA-256 it was reviewed against (a stale incident
  memory must be re-reviewed, not reused);
- `owner` and a **different** `independent_verifier` — a worker's own
  claim is not evidence;
- `claim_types` and `file_patterns` — relevance is **inferred** from
  them, not self-selected: every triggered incident must be reviewed
  and every control of every relevant incident needs a passing check
  with an evidence path in the frozen manifest;
- a `completion_claim` with scope and denominators:
  `checked_subset` may not be worded as whole-project;
  `whole_project`/`published` require checked == total;
  `published` additionally requires readback commit and CI success;
  measurement requires denominator, settings, settings verified,
  same tasks/seeds, stratified order, provider errors separate, and
  contamination status; claims require kill-criteria
  tested/killed/untested; every completion requires failures count,
  limits, and activity state with last activity (dispatched, running,
  waiting, finished and blocked are different states).

Generate the required checklist before starting work:

```sh
cargo run --locked -p mizan-seal-incident --bin incident_protocol -- --check-registry --checklist \
  --file-pattern 'crates/**' --claim-type prompt --claim-type scoring
```

## Adding an incident

A new incident is added to the registry in the same change that fixes
it, with at least one machine-checkable control. If no automated gate
or regression test can be built yet, the incident stays open in the
report — it is not closed by a checklist sentence.

## Honest limit

The gate forces fields, denominators, independent verification and
control evidence to exist. It cannot prove judgement inside free-text
fields, and relevance inference is conservative pattern overlap, not
semantic understanding. Residual risk is recorded per incident and
must be quoted when it bounds a claim.
