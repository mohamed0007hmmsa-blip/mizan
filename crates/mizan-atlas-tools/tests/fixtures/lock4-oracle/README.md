# LOCK4 oracle table generators (test fixtures only)

The 12 `atlas_scoped_binding` finite-domain tests compare shipped
Rust hash/globmatch/json/py behavior against expected-output tables
produced by an independent Python 3.12.3 reference (unicodedata
15.0.0). The tables (~35 MB) are generated, never committed; every
table's SHA-256 is pinned in the test, so a generator or Python
version drift fails loudly instead of silently changing the oracle.

This is test-oracle tooling only: no shipped engine, gate, or
release binary depends on Python at runtime.

Regenerate (CI does this for the atlas test shard):

```sh
export LOCK4_ORACLE_OUT="$(mktemp -d)"
python3 blue3/gen_scoped_tables.py   # LOCK3 tables + manifest
python3 blue4/gen_lock4_tables.py    # LOCK4 tables (copies unchanged
                                     # LOCK3 tables hash-verified)
export MIZAN_SCOPED_TABLES="$LOCK4_ORACLE_OUT/blue4/tables"
cargo test --release -p mizan-atlas-tools --test atlas_scoped_binding
```

Both generators assert Python exactly 3.12.3 and unicodedata
15.0.0, because those semantics are the locked oracle identity.
Beside the headline: pass 0/11, fail 11/11, headline refused.
