# Premise binding: sculpting leaf -> theorem / code / test

Mohamed's requirement (2026-12-21): premises must be bound to code, with
Atlas linking all code to its proofs and tests.  A Lean proof guarantees
the inference, not that its premises match reality; this layer binds each
premise to the artifacts that are supposed to discharge it, and fails
loudly when a binding is missing or stale.

## Artifacts

- `proof-map/premise-registry.json` — 73 sculpting leaves, each with
  theorem links (Lean file + theorem name, bundles allowed), code link
  (Rust file + symbol), test link (file + test name), and a status that
  must be earned by the links present.
- `tools/check_premise_registry.py` — machine checker (stdlib only).
  Verifies every named symbol exists, declaration hashes are fresh
  (drift fails), file-hash drift warns (`--strict-file-hash` fails),
  theorem spans contain no sorry/admit, status is consistent with
  links, unknown keys fail.  `unlinked` leaves FAIL by default;
  `--allow-unlinked` is audit-only declared debt.
- Atlas integration: `code-atlas.toml` sets `premise_registry` +
  `premise_root`; `code_atlas.premise_stats()` adds `premise_*` counts
  to the Atlas summary.  Unconfigured = zero behaviour change.

Run the gate:

```sh
python3 tools/check_premise_registry.py --root ../.. \
  proof-map/premise-registry.json          # fails on unlinked debt
python3 tools/check_premise_registry.py --root ../.. --allow-unlinked \
  proof-map/premise-registry.json          # audit view
```

Registry paths are relative to the workspace root because the proven
leaves' theorems currently live in sibling isolated proof dirs, not in
`rust/lean/` (0 of 110 cited theorem names are declared in the product
tree).  That is a finding, not a detail to hide: integrating those
theorems into the product Lean corpus is the next binding step.

## Status meanings (discharged = proven + mirrored + tested only)

- `proven` theorem bundle bound, statement matched to leaf.
- `partial` theorem bound but wording/premise gap declared; NOT discharged.
- `tested` code + test bound, no theorem claim.
- `empirical` test bound, quantitative claim measured externally; NOT discharged.
- `unlinked` no theorem/test binding (mechanism code may be recorded);
  gate fails.  This is counted debt, never silently dropped.

## Measured state 2026-12-21 (checker output, not prose)

73 leaves: proven 16, tested 3, partial 5, empirical 7, unlinked 42.
143 links (110 theorem + 23 code + 10 test), 143 fresh, 0 stale/missing.
Binding-discharged 19/73 vs sculpting-discharged 28/73: the 9 gap is
5 partial-wording proven leaves + 4 CODE-TEST simulation leaves
(4.1.3, 5.1.5, 7.1.4, 9.1.3) with no product code/test binding.

## Honest limit

Binding integrity is not truth and not extraction.  The checker proves
the named theorem/code/test exist and have not changed since binding;
it does not prove the theorem statement means the leaf (that was read
and matched by the mapping teams, re-read on hash drift), does not run
Lean or the tests, and does not prove Rust equals the Lean model.
Correspondence remains mirror + tests, exactly as proof-map cards state.
