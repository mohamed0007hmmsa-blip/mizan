#!/usr/bin/env python3
"""Tests for the comprehensive claim audit gate."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit_claims as ac

BASE = {
    "LICENSE": b"Apache License\nVersion 2.0\n",
    "crates/a/src/lib.rs": b"pub fn f() {}\n#[test]\nfn t() {}\n",
    "crates/a/Cargo.toml": b"[package]\nname='a'\n[dev-dependencies]\n"
                           b"proptest = \"1\"\n",
    "crates/a/proof/src/lib.md": b"# card\n",
    "lean/X.lean": b"theorem x : True := trivial\n#print axioms x\n",
    "Cargo.lock": b'[[package]]\nname = "a"\n\n[[package]]\n'
                  b'name = "proptest"\n',
}


class AuditClaimsTests(unittest.TestCase):
    def test_facts_computed_from_code(self):
        facts = ac.compute_facts(BASE)
        self.assertEqual(facts["rust_files"], 1)
        self.assertEqual(facts["lean_theorems"], 1)
        self.assertEqual(facts["proof_cards"], 1)
        self.assertEqual(sorted(facts["direct_external_dependencies"]),
                         ["proptest"])
        self.assertTrue(facts["licence_apache_2_only"])

    def test_clean_tree_passes(self):
        contents = dict(BASE)
        contents["README.md"] = b"1 Rust files, 1 Lean files, Apache-2.0 only.\n"
        self.assertEqual(ac.audit(contents)["blocking"], [])

    def test_stale_wording_blocks_anywhere(self):
        contents = dict(BASE)
        contents["crates/a/README.md"] = b"the sole external\ncrate is proptest\n"
        hits = ac.audit(contents)["blocking"]
        self.assertTrue(any("stale-claim" in h for h in hits), hits)

    def test_stat_contradiction_blocks_current_facing(self):
        contents = dict(BASE)
        contents["README.md"] = b"Corpus: 52 Lean files, 2,637 theorems.\n"
        hits = ac.audit(contents)["blocking"]
        self.assertTrue(any("lean_files claims 52" in h for h in hits), hits)
        self.assertTrue(any("theorems claims 2637" in h for h in hits), hits)

    def test_historical_stat_reported_not_blocked(self):
        contents = dict(BASE)
        contents["research/old-20261218.md"] = (
            b"2026-12-18 snapshot: 52 Lean files, 2,637 theorems.\n")
        report = ac.audit(contents)
        self.assertEqual(report["blocking"], [])
        self.assertTrue(report["historical_notes"])

    def test_absolute_claim_blocks_unqualified(self):
        contents = dict(BASE)
        contents["README.md"] = b"Mizan proves general intelligence.\n"
        hits = ac.audit(contents)["blocking"]
        self.assertTrue(any("absolute-claim" in h for h in hits), hits)

    def test_facts_file_mismatch_blocks(self):
        contents = dict(BASE)
        contents["docs/FACTS.json"] = b'{"rust_files": 77}\n'
        hits = ac.audit(contents)["blocking"]
        self.assertTrue(any("FACTS.json" in h for h in hits), hits)


if __name__ == "__main__":
    unittest.main(verbosity=2)
