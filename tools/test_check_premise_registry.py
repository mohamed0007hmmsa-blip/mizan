#!/usr/bin/env python3
"""Tests for check_premise_registry.py on synthetic fixtures.

Run: python3 test_check_premise_registry.py
Covers: all five statuses, unlinked/stale/missing failures, decl-hash
vs file-hash drift, duplicate-name resolution by hash, comment/string
false positives, sorry rejection, status/link consistency, path
escape, --write-hashes refresh + refusal, and the Atlas summary.
"""
import copy
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_premise_registry as gate

LEAN = """\
-- theorem fake_comment : True := trivial
namespace Demo
theorem verdict_exact (x : Nat) : x + 0 = x := by simp
theorem other_bound : True := trivial
end Demo
"""
RUST = """\
// pub fn verdict(x: i64) -> i64 { 0 }
pub fn verdict(x: i64) -> i64 {
    let s = "fn verdict() { }";
    x + 1
}
pub fn helper() -> i64 { 42 }
#[cfg(test)]
mod tests {
    #[test]
    fn verdict_adds_one() { assert_eq!(super::verdict(1), 2); }
}
"""
PYTEST = '''\
def helper():
    return 1

def test_verdict_py():
    assert helper() == 1
'''


def make_workspace(root):
    (root / "lean").mkdir(parents=True)
    (root / "crates/engine-verify/src").mkdir(parents=True)
    (root / "tools").mkdir(parents=True)
    (root / "lean/Demo.lean").write_text(LEAN)
    (root / "crates/engine-verify/src/scoring.rs").write_text(RUST)
    (root / "tools/test_scoring.py").write_text(PYTEST)


def registry():
    """One leaf per status; hashes filled by refresh_hashes()."""
    return {"schema_version": 1, "leaves": [
        {"id": "L-proven", "statement": "verdict arithmetic exact",
         "status": "proven",
         "theorem": {"file": "lean/Demo.lean",
                     "name": "Demo.verdict_exact"},
         "code": None, "test": None},
        {"id": "L-mirrored", "statement": "model mirrors verdict",
         "status": "mirrored",
         "theorem": {"file": "lean/Demo.lean",
                     "name": "verdict_exact"},
         "code": {"file": "crates/engine-verify/src/scoring.rs",
                  "name": "verdict"},
         "test": {"file": "crates/engine-verify/src/scoring.rs",
                  "name": "verdict_adds_one"}},
        {"id": "L-tested", "statement": "helper behaviour pinned",
         "status": "tested", "theorem": None,
         "code": {"file": "crates/engine-verify/src/scoring.rs",
                  "name": "helper"},
         "test": {"file": "tools/test_scoring.py",
                  "name": "test_verdict_py"}},
        {"id": "L-empirical", "statement": "measured on real replies",
         "status": "empirical", "theorem": None, "code": None,
         "test": {"file": "tools/test_scoring.py",
                  "name": "test_verdict_py"},
         "note": "needs >=2 model families; not discharged"},
        {"id": "L-unlinked", "statement": "coverage completeness",
         "status": "unlinked", "theorem": None, "code": None,
         "test": None, "note": "irreducible until families exist"},
    ]}


class PremiseGateTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        make_workspace(self.root)
        self.data = registry()
        self.assertEqual(gate.refresh_hashes(self.data, self.root), [])

    def tearDown(self):
        self.tmp.cleanup()

    def check(self, data=None, **kw):
        return gate.check_registry(data or self.data, self.root, **kw)

    def test_all_statuses_and_summary_counts(self):
        errors, warnings, summary = self.check(allow_unlinked=True)
        self.assertEqual(errors, [])
        self.assertEqual(warnings, [])
        self.assertEqual(summary["premise_leaves"], 5)
        self.assertEqual(summary["premise_discharged"], 3)
        self.assertEqual(summary["premise_empirical"], 1)
        self.assertEqual(summary["premise_unlinked"], 1)
        self.assertEqual(summary["premise_unlinked_ids"], ["L-unlinked"])
        self.assertEqual(summary["premise_links"], 7)
        self.assertEqual(summary["premise_links_fresh"], 7)
        self.assertTrue(summary["premise_ok"])

    def test_unlinked_fails_by_default(self):
        errors, _w, summary = self.check()
        self.assertEqual(len(errors), 1)
        self.assertIn("L-unlinked: unlinked", errors[0])
        self.assertFalse(summary["premise_ok"])

    def test_empirical_passes_default_fails_strict(self):
        data = copy.deepcopy(self.data)
        data["leaves"] = [l for l in data["leaves"]
                          if l["status"] == "empirical"]
        self.assertEqual(self.check(data)[0], [])
        errors, _w, _s = self.check(data, strict=True)
        self.assertEqual(len(errors), 1)
        self.assertIn("empirical leaf under --strict", errors[0])

    def test_decl_drift_fails_file_drift_warns(self):
        path = self.root / "crates/engine-verify/src/scoring.rs"
        path.write_text(RUST + "\npub fn unrelated() {}\n")
        errors, warnings, summary = self.check(allow_unlinked=True)
        self.assertEqual(errors, [])          # decls unchanged
        self.assertTrue(warnings)             # file context changed
        self.assertEqual(summary["premise_links_stale"], 0)
        errors, _w, _s = self.check(allow_unlinked=True,
                                    strict_file_hash=True)
        self.assertTrue(any("strict file hash" in e for e in errors))
        # Now change the bound declaration itself.
        path.write_text(RUST.replace("x + 1", "x + 2"))
        errors, _w, summary = self.check(allow_unlinked=True)
        self.assertTrue(any("decl hash drift" in e for e in errors))
        self.assertIn("L-mirrored", summary["premise_stale_ids"])
        errors, warnings, _s = self.check(allow_unlinked=True,
                                          allow_stale=True)
        self.assertEqual(errors, [])
        self.assertTrue(any("drift" in w for w in warnings))

    def test_missing_symbol_and_file(self):
        data = copy.deepcopy(self.data)
        data["leaves"][0]["theorem"]["name"] = "no_such_theorem"
        data["leaves"][1]["code"]["file"] = "crates/nope.rs"
        errors, _w, summary = self.check(data, allow_unlinked=True)
        self.assertTrue(any("no theorem/lemma" in e for e in errors))
        self.assertTrue(any("missing file" in e for e in errors))
        self.assertEqual(summary["premise_links_missing"], 2)

    def test_comment_and_string_are_not_declarations(self):
        data = copy.deepcopy(self.data)
        data["leaves"][0]["theorem"]["name"] = "fake_comment"
        errors, _w, _s = self.check(data, allow_unlinked=True)
        self.assertTrue(any("no theorem/lemma fake_comment" in e
                            for e in errors))

    def test_sorry_theorem_rejected(self):
        (self.root / "lean/Demo.lean").write_text(
            LEAN.replace("by simp", "by sorry"))
        data = copy.deepcopy(self.data)
        gate.refresh_hashes(data, self.root)  # hashes now match sorry
        errors, _w, _s = self.check(data, allow_unlinked=True)
        self.assertTrue(any("sorry/admit" in e for e in errors))

    def test_status_link_consistency(self):
        data = copy.deepcopy(self.data)
        data["leaves"][1]["test"] = None          # mirrored w/o test
        data["leaves"][2]["theorem"] = copy.deepcopy(
            data["leaves"][0]["theorem"])          # tested + theorem
        data["leaves"][3]["note"] = ""             # empirical no note
        data["leaves"][4]["code"] = copy.deepcopy(
            data["leaves"][2]["code"])             # unlinked + code
        errors, _w, _s = self.check(data, allow_unlinked=True)
        joined = "\n".join(errors)
        self.assertIn("mirrored requires a test link", joined)
        self.assertIn("tested forbids a theorem link", joined)
        self.assertIn("empirical requires a note", joined)
        # unlinked may record mechanism code (no forbids error), but
        # the gate fails it by default: that failure is the point
        self.assertNotIn("unlinked forbids", joined)
        errors2, _w2, _s2 = self.check(data)
        self.assertIn("unlinked leaf", "\n".join(errors2))

    def test_non_test_function_rejected_as_test(self):
        data = copy.deepcopy(self.data)
        data["leaves"][2]["test"] = {"file": "tools/test_scoring.py",
                                     "name": "helper",
                                     "sha256": "0" * 64,
                                     "decl_sha256": "0" * 64}
        errors, _w, _s = self.check(data, allow_unlinked=True)
        self.assertTrue(any("is not a test" in e for e in errors))

    def test_duplicate_names_resolved_by_decl_hash(self):
        path = self.root / "crates/engine-verify/src/scoring.rs"
        path.write_text(RUST + "\nimpl Foo { pub fn verdict() {} }\n")
        # Two `verdict` decls now; bound hash matches the first.
        errors, _w, _s = self.check(allow_unlinked=True)
        self.assertFalse(any("decl hash drift" in e for e in errors))

    def test_path_escape_and_bad_schema_and_duplicates(self):
        data = copy.deepcopy(self.data)
        data["leaves"][0]["theorem"]["file"] = "../outside.lean"
        data["leaves"].append(copy.deepcopy(data["leaves"][0]))
        errors, _w, _s = self.check(data, allow_unlinked=True)
        self.assertTrue(any("stay under root" in e for e in errors))
        self.assertTrue(any("duplicate leaf id" in e for e in errors))
        errors, _w, _s = self.check({"schema_version": 99,
                                     "leaves": []})
        self.assertEqual(len(errors), 1)

    def test_forbidden_claim_in_note(self):
        data = copy.deepcopy(self.data)
        data["leaves"][3]["note"] = "executable-proven by measurement"
        errors, _w, _s = self.check(data, allow_unlinked=True)
        self.assertTrue(any("forbidden claim" in e for e in errors))

    def test_unknown_keys_and_source_provenance(self):
        data = copy.deepcopy(self.data)
        data["leaves"][0]["theorm"] = data["leaves"][0].pop("theorem")
        errors, _w, _s = self.check(data, allow_unlinked=True)
        self.assertTrue(any("unknown keys" in e for e in errors))
        import hashlib
        src = self.root / "sculpting.md"
        src.write_text("67 leaves\n")
        data = copy.deepcopy(self.data)
        data["source"] = {"file": "sculpting.md", "sha256":
                          hashlib.sha256(src.read_bytes()).hexdigest()}
        self.assertEqual(self.check(data, allow_unlinked=True)[0], [])
        src.write_text("68 leaves\n")
        errors, _w, _s = self.check(data, allow_unlinked=True)
        self.assertTrue(any("source document changed" in e
                            for e in errors))

    def test_write_hashes_cli_roundtrip_and_refusal(self):
        reg = self.root / "proof-map/premise-registry.json"
        reg.parent.mkdir()
        bare = registry()
        reg.write_text(json.dumps(bare))
        rc = gate.main([str(reg), "--write-hashes"])
        self.assertEqual(rc, 0)
        rc = gate.main([str(reg), "--allow-unlinked", "--json"])
        self.assertEqual(rc, 0)
        rc = gate.main([str(reg)])  # unlinked leaf: gate fails
        self.assertEqual(rc, 1)
        bare["leaves"][0]["theorem"]["name"] = "ghost"
        reg.write_text(json.dumps(bare))
        rc = gate.main([str(reg), "--write-hashes"])
        self.assertEqual(rc, 1)  # refuses to bless a dangling link

    def test_default_registry_path_is_product_layout(self):
        # No-argument invocation must resolve <root>/proof-map/
        # premise-registry.json relative to tools/, not a
        # nonexistent tools/premise-registry.json (2026-12-21).
        import inspect
        src = inspect.getsource(gate.main)
        self.assertIn('"proof-map" / "premise-registry.json"', src)
        self.assertNotIn('parent \\\n            / "premise-registry.json"', src)


if __name__ == "__main__":
    unittest.main(verbosity=2)
