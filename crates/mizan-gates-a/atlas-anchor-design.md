# Atlas anchor design — coordinated-rewrite detection (2026-12-28, lock v1)

## Problem, stated exactly

The Atlas self-binding (36 named segments since the rung10 denominator
lock v2 expansion 2026-12-28; 26 before it) binds sources, proof
cards, proof-map denominator entries, registry, explanation, Lean
statement and the behavioral-obligation registry to each other.
Anyone who rewrites **all** of them consistently and regenerates
rebinds green; `coordinated_rewrite_rebinds` proves this in
`lean/AtlasSelfBind.lean`. Binding alone is integrity against
partial drift, not against a coordinated rewrite.

## Implemented now (local, no key, no publication)

`proof-map/atlas-anchor.json` is an append-only hash chain outside
the regenerated bound set:

- `--write` regenerates registry/explanation/Lean and **never**
  writes the anchor file.
- Each anchor entry chains `prev_root` to a root over the snapshot:
  registry, explanation and Lean file hashes; the canonical
  projection hash of the denominator proof-map entries (36 since
  rung10; seq1-10 entries bind their historical 26); sources
  root and cards root over all denominator segments; the gate source
  hash; the obligation-registry hash; segment count (bound per entry).
- Default gate run and `--anchor-check` verify the chain and the
  latest entry against the live tree, fail-closed: missing,
  corrupted, truncated, reordered or tampered anchor refuses with
  a named error, never defaults to pass.
- `--anchor-append` is the deliberate, visible rebind act: it
  refuses unless the tree is internally consistent, verifies any
  existing chain first, and appends a new entry (`external_anchor:
  null` = chained locally, not yet published outside the repo).
- Detection scope, inseparable from the claim: a coordinated
  rewrite of the bound set is detected **while the anchor file is
  intact**. Rewriting the anchor file together with the bound set
  is detected only once an anchor root exists outside the repo.
  That external step is prepared below and **not performed**; no
  key, certificate or signing identity was generated in Mohamed's
  identity (or any new identity) in this track.

## Options for the external root (Mohamed decides)

### Option 1 — Public git commit anchor (recommended first step)

Include `proof-map/atlas-anchor.json` in the already-approved
upload flow. Every published commit containing it anchors all
roots up to that commit through the hosting copy and commit
graph. Verification: read the anchor file at a named published
commit and check the local chain has that root as a prefix.

- Trust root: the git host plus Mohamed's account.
- Who can rewrite undetected: only someone who can also rewrite
  the published history on the host and every clone.
- Cost: zero new accounts, zero keys; rides the existing publish
  gate and his approval.
- Limit: anchors only at upload cadence; local work between
  uploads is chain-visible but not external.

### Option 2 — Transparency log (strongest, later)

Submit each new root to a public append-only log (Sigstore
Rekor-style) and store log index, inclusion proof and checkpoint
in the anchor entry; verify offline against the checkpoint.

- Trust root: the log operator plus witness/checkpoint policy.
- Who can rewrite undetected: no one without breaking the log's
  append-only property or its checkpoint distribution.
- Cost: external service dependency, network at anchor time, new
  verification surface; keyless identity is still an identity
  decision for Mohamed, not for the agent.
- Limit: log availability/policy; premature before promotion.

### Option 3 — Signed release / release-notes root (release-time)

Print the anchor root in the separate Atlas/Mizan release notes
and asset checksums, optionally with host artifact attestation
(keyless, tied to the repository workflow identity, no personal
key).

- Trust root: the release host and workflow identity.
- Cost: only as frequent as releases; does not anchor
  between-release states.
- Limit: weaker cadence than Option 1 for this threat.

### Option 4 — RFC 3161 timestamp (not recommended now)

A timestamp authority token over the root proves
existence-at-time, not authorship or history. Weaker than the
commit graph for rewrite detection; keep only as a fallback if
host trust is rejected.

## Recommendation and the exact pending decision

Implement nothing further until Mohamed chooses. Recommendation:
**Option 1 at the next approved upload** (include the anchor file;
the published commit becomes the external root), add Option 3
when separate releases happen, revisit Option 2 at promotion.

Decision needed from Mohamed, accept or reject as written:
"At the next approved upload, publish `proof-map/atlas-anchor.json`
with the tree so its root is anchored by the public commit; until
then report the anchor as local-only, external publication
pending." No key ceremony is required for Option 1. If he instead
wants signing (Options 2/3 with a personal key), the key must be
generated by him, in his identity, in a separate approved step —
never by the agent in his name.
