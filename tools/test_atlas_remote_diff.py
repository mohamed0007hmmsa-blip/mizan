#!/usr/bin/env python3
"""Tests for tools/atlas_remote_diff.py.

Run: python3 tools/test_atlas_remote_diff.py
Covers: manifest hashing/exclusions/symlink refusal, local-only /
remote-only / differing classification with denominators, the
evidence rule (unverified manifest => unknown, never a match),
inconsistent-hash refusal, impact + proof cards for differing
files, exact-path starts, and the fetch traversal with a fake
connector reader (including a moved head).
"""
import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import atlas_remote_diff as rd


def blob(data: bytes) -> str:
    return rd.git_blob_sha(data)


def readback_manifest(files):
    return {
        "schema": rd.REMOTE_SCHEMA,
        "source": "github-connector-tree-read",
        "owner": "o", "repo": "r", "branch": "main",
        "commit_sha": "a" * 40,
        "read_at": "2026-12-20T22:00:00+00:00",
        "readback": {"complete_tree": True, "head_rechecked": True,
                     "method": "test"},
        "files": files,
    }


def atlas_fixture():
    # scoring.rs <- lib.rs (reference), scoring proof card ->
    # scoring.rs + Lean file; other/scoring.rs is a same-name trap.
    nodes = [
        {"id": "f1", "kind": "file", "name": "scoring.rs",
         "path": "crates/v/src/scoring.rs"},
        {"id": "f2", "kind": "file", "name": "lib.rs",
         "path": "crates/v/src/lib.rs"},
        {"id": "f3", "kind": "file", "name": "Scoring.lean",
         "path": "lean/Scoring.lean"},
        {"id": "f4", "kind": "file", "name": "scoring.rs",
         "path": "crates/other/src/scoring.rs"},
        {"id": "c1", "kind": "proof_card", "name": "scoring.md",
         "path": "crates/v/proof/src/scoring.md"},
        {"id": "i1", "kind": "fn", "name": "score",
         "path": "crates/v/src/scoring.rs"},
    ]
    edges = [
        {"src": "f1", "dst": "i1", "dimension": "D1_structure",
         "type": "contains"},
        {"src": "f2", "dst": "i1", "dimension": "D3_semantic",
         "type": "references"},
        {"src": "c1", "dst": "f1", "dimension": "D4_proof",
         "type": "certifies_segment"},
        {"src": "c1", "dst": "f3", "dimension": "D4_proof",
         "type": "proof_card_links"},
    ]
    return {"nodes": nodes, "edges": edges}


class RemoteDiffTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        (self.root / "crates/v/src").mkdir(parents=True)
        (self.root / "crates/v/src/scoring.rs").write_bytes(b"score v2\n")
        (self.root / "README.md").write_bytes(b"same\n")
        (self.root / "new_local.rs").write_bytes(b"only local\n")
        (self.root / ".github/workflows").mkdir(parents=True)
        (self.root / ".github/workflows/release.yml").write_bytes(b"x")
        (self.root / "target").mkdir()
        (self.root / "target/junk").write_bytes(b"junk")

    def tearDown(self):
        self.tmp.cleanup()

    def remote_doc(self):
        return readback_manifest({
            "crates/v/src/scoring.rs": {
                "git_blob_sha": blob(b"score v1\n"),
                "sha256": hashlib.sha256(b"score v1\n").hexdigest(),
                "bytes": 9},
            "README.md": {"git_blob_sha": blob(b"same\n")},
            "gone_remote.rs": {"git_blob_sha": blob(b"only remote\n")},
        })

    def test_classification_and_counts(self):
        report = rd.build_report(self.root, self.remote_doc(),
                                 atlas_fixture(), depth=2)
        self.assertEqual(report["verdict"],
                         "differs-from-remote-readback")
        self.assertIs(report["matches_remote"], False)
        self.assertEqual(report["counts"], {
            "local_files": 3, "remote_files": 3, "identical": 1,
            "differing": 1, "local_only": 1, "remote_only": 1,
            "excluded_local": 2})
        self.assertEqual([d["path"] for d in report["differing"]],
                         ["crates/v/src/scoring.rs"])
        self.assertEqual([e["path"] for e in report["local_only"]],
                         ["new_local.rs"])
        self.assertEqual(report["remote_only"], ["gone_remote.rs"])
        excluded = {e["path"] for e in report["excluded_local"]}
        self.assertIn(".github/workflows/release.yml", excluded)
        self.assertIn("target/", excluded)

    def test_differing_impact_and_proof_cards(self):
        report = rd.build_report(self.root, self.remote_doc(),
                                 atlas_fixture(), depth=2)
        impact = report["differing"][0]["impact"]
        self.assertTrue(impact["in_atlas"])
        self.assertEqual(impact["impact_files"],
                         ["crates/v/src/lib.rs"])
        self.assertEqual(impact["impact_proof_cards"],
                         ["crates/v/proof/src/scoring.md"])
        # Same-name trap: other crate's scoring.rs never merged.
        self.assertNotIn("crates/other/src/scoring.rs",
                         impact["impact_files"])
        self.assertEqual(report["impact_union"]["proof_card_count"], 1)
        # Local-only file outside the atlas: not computed, not zero.
        local_impact = report["local_only"][0]["impact"]
        self.assertFalse(local_impact["in_atlas"])
        self.assertIn("not zero", local_impact["note"])

    def test_verified_match(self):
        local = rd.local_manifest(self.root)["files"]
        doc = readback_manifest(
            {rel: {"git_blob_sha": e["git_blob_sha"]}
             for rel, e in local.items()})
        report = rd.build_report(self.root, doc, None)
        self.assertEqual(report["verdict"], "matches-remote-readback")
        self.assertIs(report["matches_remote"], True)
        self.assertEqual(report["counts"]["identical"], 3)

    def test_unverified_manifest_never_matches(self):
        local = rd.local_manifest(self.root)["files"]
        doc = {"files": {rel: e["git_blob_sha"]
                         for rel, e in local.items()}}
        report = rd.build_report(self.root, doc, None)
        self.assertEqual(report["claim_level"],
                         "unverified-remote-manifest")
        self.assertEqual(report["verdict"],
                         "unknown-unverified-remote-manifest")
        self.assertIsNone(report["matches_remote"])
        self.assertTrue(report["evidence_reasons"])
        # Partial readback attestation also downgrades.
        doc2 = readback_manifest(doc["files"])
        doc2["readback"]["head_rechecked"] = False
        report2 = rd.build_report(self.root, doc2, None)
        self.assertIsNone(report2["matches_remote"])
        self.assertTrue(any("head" in r
                            for r in report2["evidence_reasons"]))

    def test_structural_defects_raise(self):
        for bad in (
                {"files": {"../escape": "a" * 40}},
                {"files": {"/abs": "a" * 40}},
                {"files": {"a.rs": "not-a-hash"}},
                {"files": {"a.rs": {"git_blob_sha": "A" * 40}}},
                {"files": []},
                "not an object"):
            with self.assertRaises(rd.DiffError):
                rd.validate_remote_manifest(bad)

    def test_inconsistent_hash_evidence_raises(self):
        doc = readback_manifest({
            "README.md": {
                "git_blob_sha": blob(b"same\n"),
                "sha256": hashlib.sha256(b"different\n").hexdigest()}})
        with self.assertRaises(rd.DiffError):
            rd.build_report(self.root, doc, None)

    def test_symlink_refused(self):
        (self.root / "link.rs").symlink_to(
            self.root / "crates/v/src/scoring.rs")
        with self.assertRaises(rd.DiffError):
            rd.local_manifest(self.root)

    def test_fetch_traversal_and_moved_head(self):
        tree = {
            "": [{"type": "dir", "path": "crates"},
                 {"type": "file", "path": "README.md",
                  "sha": blob(b"same\n")}],
            "crates": [{"type": "file", "path": "crates/a.rs",
                        "sha": blob(b"a\n")}],
        }
        heads = iter(["b" * 40, "b" * 40])

        def reader(tool, args):
            if tool == "list_commits":
                return [{"sha": next(heads)}]
            self.assertEqual(args["ref"], "b" * 40)
            return tree[args["path"]]

        doc = rd.fetch_remote_manifest("o", "r", "main", reader)
        self.assertEqual(sorted(doc["files"]),
                         ["README.md", "crates/a.rs"])
        self.assertEqual(
            rd.validate_remote_manifest(doc)["claim_level"],
            "remote-readback")
        heads = iter(["b" * 40, "c" * 40])
        with self.assertRaises(rd.DiffError):
            rd.fetch_remote_manifest("o", "r", "main", reader)

    def test_cli_exit_codes(self):
        local = rd.local_manifest(self.root)["files"]
        doc = readback_manifest(
            {rel: e["git_blob_sha"] for rel, e in local.items()})
        path = self.root / "remote.json"
        path.write_text(json.dumps(doc))
        # The manifest file itself is now a local-only file, so a
        # verified difference (3), and --require-match fails (1).
        import contextlib
        import io
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(rd.main(
                ["--root", str(self.root), "--no-impact",
                 "--remote-manifest", str(path)]), 3)
            self.assertEqual(rd.main(
                ["--root", str(self.root), "--no-impact",
                 "--remote-manifest", str(path),
                 "--require-match"]), 1)
            self.assertEqual(rd.main(
                ["--root", str(self.root), "--no-impact"]), 2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
