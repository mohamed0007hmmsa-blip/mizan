#!/usr/bin/env python3
"""Tests for publish_corrections manifest/compare/secret/evidence rules."""

import copy
import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import publish_corrections as pc
import publish_evidence as pe


class PublishCorrectionsTests(unittest.TestCase):
    def test_manifest_exclusions(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for rel in (
                "README.md",
                "LICENSE",
                "crates/a/src/lib.rs",
                "target/debug/junk",
                "tools/code-atlas/out/atlas.json",
                ".github/workflows/release.yml",
                ".github/workflows/ci.yml",
                "x.muse-github-snapshot-sync.json",
                "__pycache__/m.pyc",
            ):
                path = root / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("x", encoding="utf-8")
            self.assertEqual(
                pc.manifest_paths(root),
                [".github/workflows/ci.yml", "LICENSE", "README.md",
                 "crates/a/src/lib.rs"],
            )

    def test_blob_sha_matches_git(self):
        # git hash-object of "hello\n" is a well-known constant.
        self.assertEqual(
            pc.git_blob_sha(b"hello\n"),
            "ce013625030ba8dba906f756967f9e9ca394464a",
        )

    def test_compare_classifies(self):
        contents = {"a.txt": b"hello\n", "b.txt": b"new", "c.txt": b"changed"}
        remote = {
            "a.txt": pc.git_blob_sha(b"hello\n"),
            "c.txt": pc.git_blob_sha(b"old"),
            "z.txt": pc.git_blob_sha(b"extra"),
        }
        differing, missing, extra = pc.compare(contents, remote)
        self.assertEqual(differing, ["c.txt"])
        self.assertEqual(missing, ["b.txt"])
        self.assertEqual(extra, ["z.txt"])

    def test_secret_scan(self):
        self.assertEqual(pc.secret_scan({"a.md": b"plain text"}), [])
        self.assertEqual(
            pc.secret_scan({"a.md": b"key sk-" + b"a" * 24}), ["a.md"]
        )

    def test_stale_claim_scan_catches_refuted_wordings(self):
        # Incident 2026-12-20 regression: every refuted wording, even
        # wrapped across lines, must stop a publish; the corrected
        # wording and the scanner's own pattern definitions must not.
        planted = {
            "crates/x/README.md": b"the workspace's sole external\ncrate is proptest",
            "crates/y/README.md": "الاعتماد الخارجي الوحيد proptest".encode(),
            "crates/z/README.md": b"with proptest 1.12.0 (MIT OR Apache-2.0, dev only)",
            "crates/w/Cargo.toml": b"# exact version\n# pinned in the workspace Cargo.lock",
            "crates/v/src/lib.rs": b"//! dual-licensed MIT OR Apache-2.0",
        }
        hits = pc.stale_claim_scan(planted)
        self.assertEqual(len(hits), 5, hits)
        corrected = {
            "README.md": (
                b"proptest is the sole direct external dependency; its "
                b"authors offer it under either MIT or Apache-2.0; that "
                b"choice applies to proptest only, and Mizan itself is "
                b"Apache-2.0 only. Cargo.toml requires proptest = \"1\"; "
                b"the local lockfile resolved 1.12.0 and Cargo.lock is "
                b"git-ignored."
            ),
            "tools/publish_corrections.py": b"sole external crate",
        }
        self.assertEqual(pc.stale_claim_scan(corrected), [])

    def test_push_chunk_cap_is_512_kib(self):
        # Incident push-chunk-mcp-body-limit (2026-12-21): the old
        # 14 MiB cap sent 98 files / 6,672,684 raw bytes as one MCP
        # request body and the push was rejected with HTTP 413.
        self.assertEqual(pc.MAX_PUSH_BYTES, 512 * 1024)

    def test_push_chunks_respect_byte_cap_except_single_oversize(self):
        contents = {
            "a": b"x" * 300,
            "b": b"x" * 300,
            "big": b"x" * 5000,
            "c": b"x" * 100,
            "d": b"x" * 100,
        }
        chunks = pc.chunk_push_paths(
            list(contents), contents, max_bytes=512, max_files=400)
        for chunk in chunks:
            total = sum(len(contents[rel]) for rel in chunk)
            self.assertTrue(total <= 512 or len(chunk) == 1,
                            (chunk, total))
        # The oversize file goes alone, never split or dropped.
        self.assertIn(["big"], chunks)

    def test_push_chunks_respect_file_count_cap(self):
        contents = {f"f{i}": b"x" for i in range(10)}
        chunks = pc.chunk_push_paths(
            list(contents), contents, max_bytes=10 ** 9, max_files=3)
        self.assertEqual([len(c) for c in chunks], [3, 3, 3, 1])

    def test_push_chunks_preserve_every_path_exactly_once_in_order(self):
        contents = {f"f{i}": b"x" * (i * 37 % 211) for i in range(50)}
        changed = list(contents)
        chunks = pc.chunk_push_paths(
            changed, contents, max_bytes=256, max_files=7)
        self.assertEqual([rel for chunk in chunks for rel in chunk],
                         changed)

    def test_actual_98_file_changed_set_splits_under_cap(self):
        # Regression for the 2026-12-21 HTTP 413: the evidence
        # packet's 98 changed files (6,672,684 raw bytes then) must
        # not go as one chunk again.  Sizes are read from the live
        # tree, so this re-measures the real set on every gate run.
        root = Path(__file__).resolve().parent.parent
        packet = json.loads(
            (root / "research/publish-evidence-20261221.json")
            .read_text(encoding="utf-8"))
        changed = packet["file_patterns"]
        self.assertGreaterEqual(len(changed), 98)
        contents = {rel: (root / rel).read_bytes() for rel in changed}
        chunks = pc.chunk_push_paths(changed, contents)
        self.assertGreater(len(chunks), 1)
        for chunk in chunks:
            total = sum(len(contents[rel]) for rel in chunk)
            self.assertTrue(
                total <= pc.MAX_PUSH_BYTES or len(chunk) == 1,
                (chunk, total))
            self.assertLessEqual(len(chunk), pc.MAX_PUSH_FILES)
        self.assertEqual([rel for chunk in chunks for rel in chunk],
                         changed)

    def test_non_utf8_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "bin.dat").write_bytes(b"\xff\xfe")
            with self.assertRaises(SystemExit):
                pc.read_manifest(root, ["bin.dat"])


_REGISTRY = {
    "schema_version": 1,
    "purpose": "test registry",
    "incidents": [{
        "id": "test-incident", "date": "2026-12-20",
        "title": "Subset review claimed as whole",
        "source": "test", "what_happened": "subset claimed whole",
        "root_cause": "no denominator",
        "triggers": ["docs", "README.md"],
        "controls": [{"id": "denominator", "kind": "automated_gate",
                      "description": "checked denominator required",
                      "evidence_paths": ["tools/test_example.py"]}],
        "residual_risk": "judgement in text fields",
        "completion_rule": "subset is claimed as subset",
    }],
}
_REGISTRY_BYTES = (json.dumps(_REGISTRY) + "\n").encode()


class PublishEvidenceTests(unittest.TestCase):
    CONTENTS = {
        "docs/INCIDENT_REGISTRY.json": _REGISTRY_BYTES,
        "README.md": b"Assumption: hH remains unproven.\n",
        "lean/Example.lean": (
            b"theorem example_holds : True := trivial\n"
            b"#print axioms example_holds\n"
        ),
        "tools/test_example.py": b"# regression test\n",
    }
    PACKET = {
        "schema_version": 1,
        "improvement": "Example proven/tested improvement",
        "basis_claim_ids": ["proved", "tested"],
        "claims": [
            {
                "id": "proved",
                "text": "The example property holds under hH.",
                "status": "proven",
                "lean_refs": [{"file": "lean/Example.lean",
                               "theorem": "example_holds"}],
                "premises": ["hH remains unproven."],
            },
            {
                "id": "tested",
                "text": "The executable regression passes.",
                "status": "tested",
                "evidence_refs": [{"path": "tools/test_example.py",
                                   "result": "passed in the full gate"}],
            },
            {
                "id": "bridge",
                "text": "hH remains unproven.",
                "status": "assumption",
                "claimed_as_proven": False,
                "label": "Assumption: hH remains unproven.",
                "labelled_in": ["README.md"],
            },
        ],
        "assumptions": [
            {
                "text": "hH remains unproven.",
                "claimed_as_proven": False,
                "label": "Assumption: hH remains unproven.",
                "labelled_in": ["README.md"],
            }
        ],
        "refutations_attempted": ["Searched for a counterexample."],
        "file_patterns": ["README.md", "lean/*.lean", "tools/test_*.py"],
        "incident_review": {
            "registry_path": "docs/INCIDENT_REGISTRY.json",
            "registry_sha256": hashlib.sha256(_REGISTRY_BYTES).hexdigest(),
            "owner": "worker-a",
            "independent_verifier": "verifier-b",
            "claim_types": ["docs", "code", "proof"],
            "file_patterns": ["README.md", "lean/*.lean",
                              "tools/test_*.py"],
            "reviewed_incident_ids": ["test-incident"],
            "checks": [{"incident_id": "test-incident",
                        "control_id": "denominator", "result": "pass",
                        "evidence_path": "tools/test_example.py",
                        "detail": "denominator checked"}],
            "completion_claim": {
                "text": "Checked subset complete.",
                "scope": "checked_subset",
                "checked_files": 3, "total_files": 520,
                "failures": 0, "limits": "subset only",
                "activity": {"state": "finished",
                             "last_activity": "gate re-read"},
            },
        },
        "content_verification": {
            "method": "audit_claims.py line-by-line claim audit",
            "blocking_contradictions": 0,
            "files_scanned": 3,
            "lines_scanned": 5,
            "file_patterns": ["README.md", "lean/*.lean", "tools/test_*.py"],
        },
    }

    def test_valid_packet_and_coverage(self):
        summary = pe.validate_evidence(copy.deepcopy(self.PACKET), self.CONTENTS)
        self.assertEqual(summary["basis_claim_ids"], ["proved", "tested"])
        pe.validate_changed_coverage(
            summary, ["README.md", "research/evidence.json"],
            "research/evidence.json")
        with self.assertRaises(pe.EvidenceError):
            pe.validate_changed_coverage(
                summary, ["crates/a/src/lib.rs"], "research/evidence.json")

    def test_assumption_cannot_be_basis_or_claimed_proven(self):
        packet = copy.deepcopy(self.PACKET)
        packet["basis_claim_ids"] = ["bridge"]
        with self.assertRaises(pe.EvidenceError):
            pe.validate_evidence(packet, self.CONTENTS)
        packet = copy.deepcopy(self.PACKET)
        packet["claims"][2]["claimed_as_proven"] = True
        with self.assertRaises(pe.EvidenceError):
            pe.validate_evidence(packet, self.CONTENTS)

    def test_proven_claim_needs_checked_lean_theorem_and_labelled_premise(self):
        packet = copy.deepcopy(self.PACKET)
        packet["claims"][0]["lean_refs"][0]["theorem"] = "missing_theorem"
        with self.assertRaises(pe.EvidenceError):
            pe.validate_evidence(packet, self.CONTENTS)
        packet = copy.deepcopy(self.PACKET)
        packet["claims"][0]["premises"] = ["An unlisted premise."]
        with self.assertRaises(pe.EvidenceError):
            pe.validate_evidence(packet, self.CONTENTS)
        contents = dict(self.CONTENTS)
        contents["lean/Example.lean"] = b"theorem example_holds : True := trivial\n"
        with self.assertRaises(pe.EvidenceError):
            pe.validate_evidence(copy.deepcopy(self.PACKET), contents)

    def test_diff_match_alone_is_not_completeness(self):
        # Mohamed's protocol: no content verification, no publish --
        # however exact the local/remote diff is.
        packet = copy.deepcopy(self.PACKET)
        del packet["content_verification"]
        with self.assertRaises(pe.EvidenceError):
            pe.validate_evidence(packet, self.CONTENTS)
        packet = copy.deepcopy(self.PACKET)
        packet["content_verification"]["blocking_contradictions"] = 1
        with self.assertRaises(pe.EvidenceError):
            pe.validate_evidence(packet, self.CONTENTS)

    def test_missing_incident_review_rejected(self):
        packet = copy.deepcopy(self.PACKET)
        del packet["incident_review"]
        with self.assertRaises(pe.EvidenceError):
            pe.validate_evidence(packet, self.CONTENTS)
        packet = copy.deepcopy(self.PACKET)
        packet["incident_review"]["independent_verifier"] = "worker-a"
        with self.assertRaises(pe.EvidenceError):
            pe.validate_evidence(packet, self.CONTENTS)

    def test_unlabelled_assumption_and_missing_refutation_rejected(self):
        packet = copy.deepcopy(self.PACKET)
        packet["assumptions"][0]["label"] = "Not in the README"
        with self.assertRaises(pe.EvidenceError):
            pe.validate_evidence(packet, self.CONTENTS)
        packet = copy.deepcopy(self.PACKET)
        packet["refutations_attempted"] = []
        with self.assertRaises(pe.EvidenceError):
            pe.validate_evidence(packet, self.CONTENTS)


if __name__ == "__main__":
    unittest.main(verbosity=2)
