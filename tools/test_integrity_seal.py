#!/usr/bin/env python3
"""Tests for the SHA-256 integrity seal and its publish-gate binding."""

import copy
import hashlib
import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import integrity_seal as seal_mod
import publish_evidence as pe


def make_contents():
    prompt = "Draw it. No seed here."
    battery = [{
        "id": "t1", "family": "symmetry", "seed": 7001,
        "prompt": prompt,
        "prompt_sha256": hashlib.sha256(prompt.encode()).hexdigest(),
        "task": {"seed": 7001, "ideal_rows": ["."]},
    }]
    raw = {"id": "t1", "model": "m", "seed": 7001,
           "prompt_sha256": battery[0]["prompt_sha256"],
           "reply_verbatim": ".", "verdict": 1}
    return {
        "README.md": ("# M\n\n## Measured results (x)\n\n| A | 1 |\n\n"
                      "## Next\n").encode(),
        "lean/Example.lean": b"theorem t : True := trivial\n",
        "lean-toolchain": b"leanprover/lean4:v4.36.0\n",
        "research/report.md": b"strict 1/1\n",
        "runs/battery.json": json.dumps(battery).encode(),
        "runs/raw.jsonl": (json.dumps(raw) + "\n").encode(),
    }


def make_seal(contents, previous=None, sequence=1):
    return seal_mod.build_seal(
        contents, seal_id="s1", run_id="run1", engine_build="build1",
        battery_path="runs/battery.json", raw_paths=["runs/raw.jsonl"],
        report_path="research/report.md",
        readme_heading="## Measured results (x)",
        sequence=sequence, previous_seal=previous,
        recorded_at_utc="2026-12-20T19:00:00Z")


class IntegritySealTests(unittest.TestCase):
    def test_seal_verifies_and_counts(self):
        contents = make_contents()
        summary = seal_mod.verify_seal(make_seal(contents), contents)
        self.assertEqual(summary["task_count"], 1)
        self.assertEqual(summary["lean_file_count"], 1)
        self.assertEqual(summary["raw_row_count"], 1)
        self.assertEqual(summary["reply_count"], 1)

    def test_tampered_raw_reply_rejected(self):
        contents = make_contents()
        seal = make_seal(contents)
        tampered = dict(contents)
        tampered["runs/raw.jsonl"] = contents["runs/raw.jsonl"].replace(
            b'"reply_verbatim": "."', b'"reply_verbatim": "x"')
        with self.assertRaises(seal_mod.SealError):
            seal_mod.verify_seal(seal, tampered)

    def test_tampered_seed_and_lean_and_table_rejected(self):
        contents = make_contents()
        seal = make_seal(contents)
        for path, old, new in (
            ("runs/battery.json", b"7001", b"7002"),
            ("lean/Example.lean", b"trivial", b"trivial "),
            ("README.md", b"| A | 1 |", b"| A | 2 |"),
        ):
            tampered = dict(contents)
            tampered[path] = contents[path].replace(old, new)
            with self.assertRaises(seal_mod.SealError, msg=path):
                seal_mod.verify_seal(seal, tampered)

    def test_deleted_raw_row_rejected(self):
        contents = make_contents()
        seal = make_seal(contents)
        tampered = dict(contents)
        tampered["runs/raw.jsonl"] = b""
        with self.assertRaises(seal_mod.SealError):
            seal_mod.verify_seal(seal, tampered)

    def test_freshness_claim_needs_salted_pre_run_anchor(self):
        contents = make_contents()
        seal = make_seal(contents)
        seal["commitment"]["freshness_claim"] = True
        seal["seal_sha256"] = seal_mod.sha256_hex(seal_mod.canonical(
            {k: v for k, v in seal.items() if k != "seal_sha256"}))
        with self.assertRaises(seal_mod.SealError):
            seal_mod.verify_seal(seal, contents)

    def test_same_run_reseal_cannot_move_raw_root(self):
        contents = make_contents()
        first = make_seal(contents)
        changed = dict(contents)
        changed["README.md"] = contents["README.md"].replace(
            b"| A | 1 |", b"| A | 1 |\nnote")
        second = make_seal(changed, previous=first, sequence=2)
        seal_mod.verify_seal(second, changed, previous_seal=first)
        tampered = dict(changed)
        tampered["runs/raw.jsonl"] = changed["runs/raw.jsonl"].replace(
            b'"verdict": 1', b'"verdict": 0')
        with self.assertRaises(seal_mod.SealError):
            make_seal(tampered, previous=first, sequence=2)


class PublishEvidenceSealTests(unittest.TestCase):
    def packet(self, contents, seal):
        contents = dict(contents)
        contents["research/seal.json"] = json.dumps(seal).encode()
        packet = {
            "schema_version": 1,
            "improvement": "Sealed measured table",
            "basis_claim_ids": ["measured"],
            "claims": [{
                "id": "measured", "text": "Strict 1/1.",
                "status": "measured", "denominator": "1/1",
                "settings": "test",
                "evidence_refs": [{"path": "runs/raw.jsonl",
                                   "result": "one row"}],
            }],
            "assumptions": [],
            "refutations_attempted": ["Tampered a reply; gate rejected."],
            "file_patterns": ["README.md", "runs/*", "research/*",
                              "lean/*", "lean-toolchain"],
            "content_verification": {
                "method": "test", "blocking_contradictions": 0,
                "files_scanned": len(contents), "lines_scanned": 10,
                "file_patterns": ["README.md", "runs/*", "research/*",
                                  "lean/*", "lean-toolchain"],
            },
            "integrity_seal": {
                "path": "research/seal.json",
                "seal_sha256": seal["seal_sha256"],
            },
        }
        return packet, contents

    def test_measured_claim_requires_and_verifies_seal(self):
        contents = make_contents()
        seal = make_seal(contents)
        packet, contents = self.packet(contents, seal)
        summary = pe.validate_evidence(copy.deepcopy(packet), contents)
        self.assertEqual(summary["integrity_seal"]["seal_sha256"],
                         seal["seal_sha256"])
        unsealed = copy.deepcopy(packet)
        del unsealed["integrity_seal"]
        with self.assertRaises(pe.EvidenceError):
            pe.validate_evidence(unsealed, contents)
        tampered = dict(contents)
        tampered["runs/raw.jsonl"] = contents["runs/raw.jsonl"].replace(
            b'"verdict": 1', b'"verdict": 0')
        with self.assertRaises(pe.EvidenceError):
            pe.validate_evidence(copy.deepcopy(packet), tampered)


if __name__ == "__main__":
    unittest.main(verbosity=2)
