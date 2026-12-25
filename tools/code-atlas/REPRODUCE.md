# Reproduce Atlas qualification evidence (C25)

For an independent party: no Mizan-internal state is needed.
Requirements: Python 3.12 (stdlib only), Lean 4.36.0
(`leanprover/lean4:v4.36.0`) for the proof files.

Sealed bundle (round 7): 8 files, layout preserved, plus a
`MANIFEST.sha256.json` of SHA-256 hashes:

- `tools/code_atlas.py`
- `tools/test_code_atlas.py`
- `tools/check_premise_registry.py` (premise_stats delegate)
- `tools/code-atlas/CodeAtlasProofs.lean`
- `tools/code-atlas/AtlasCriteriaProofs.lean`
- `tools/code-atlas/ATLAS_QUALIFICATION.md`
- `tools/code-atlas/REPRODUCE.md` (this file)
- `tools/code-atlas/reproduce_atlas.py` (turnkey runner)

Turnkey run (verifies the manifest, runs the tests in a clean
environment, compiles both Lean files, emits one JSON report;
a missing Lean toolchain is reported incomplete, never a pass):

```sh
python3 tools/code-atlas/reproduce_atlas.py \
  --manifest MANIFEST.sha256.json --report report.json
# expect: exit 0, "ok": true, tests ran 183, Lean axiom prints
# 78 + 195, sorryAx 0 in both. Any mismatch/missing file in the
# manifest means the bundle is not the sealed bundle.
```

Manual equivalent:

```sh
python3 -I tools/test_code_atlas.py
# expect: Ran 183 tests ... OK (count grows; failures = report)

lean tools/code-atlas/AtlasCriteriaProofs.lean
lean tools/code-atlas/CodeAtlasProofs.lean
# expect: exit 0, every #print axioms line free of sorryAx

python3 tools/code_atlas.py --root <any-rust-tree> --no-cache \
  --audit
# expect: JSON security_audit with exact denominators;
# deviation/drift are measurements, not proof claims
```

Please report: the JSON report (or test count + OK/failures, Lean
exit codes, axiom-print counts, sorryAx count), your Python and
Lean versions, and that you are outside the project. The runner
cannot certify its own externality; the reporting party declares
it.

Internal sealed-bundle reproduction (same author/machine, clean
environment, hash-verified fresh copy, tamper battery 11/11
detected) is recorded in the Team5 round-7 evidence pack. That is
**not** external reproduction: C25 closes only when a party
outside the project runs the above and reports the result. Until
then C25 stays partial, declared.
