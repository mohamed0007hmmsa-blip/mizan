#!/usr/bin/env python3
"""Tests for the incident-memory protocol gate.

Each negative test is a past incident trying to repeat itself:
forgetting a relevant incident, waiving a control, self-verifying,
claiming whole-project completion from a subset, or publishing a
measurement without denominator/provider separation.
"""

import copy
import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import incident_protocol as ip

ROOT = Path(__file__).resolve().parent.parent


def load_real():
    raw = (ROOT / ip.REGISTRY_REL).read_bytes()
    registry = json.loads(raw.decode("utf-8"))
    contents = {ip.REGISTRY_REL: raw}
    for incident in registry["incidents"]:
        for control in incident["controls"]:
            for path in control["evidence_paths"]:
                contents[path] = (ROOT / path).read_bytes()
    return registry, raw, contents


def full_review(registry, raw, file_patterns, claim_types):
    relevant = ip.relevant_incidents(registry, file_patterns, claim_types)
    return {
        "registry_path": ip.REGISTRY_REL,
        "registry_sha256": ip.registry_sha256(raw),
        "owner": "worker-a",
        "independent_verifier": "verifier-b",
        "claim_types": claim_types,
        "file_patterns": file_patterns,
        "reviewed_incident_ids": [i["id"] for i in relevant],
        "checks": [
            {"incident_id": i["id"], "control_id": c["id"],
             "result": "pass", "evidence_path": c["evidence_paths"][0],
             "detail": "checked against frozen manifest"}
            for i in relevant for c in i["controls"]
        ],
        "completion_claim": {
            "text": "Checked subset complete for the declared patterns.",
            "scope": "checked_subset",
            "checked_files": 3,
            "total_files": 520,
            "denominator": "30 tasks, 30 valid, 0 provider errors",
            "settings": "same seeds, max thinking, no tools",
            "provider_errors_separate": True,
            "failures": 0,
            "limits": "Checked subset only; residual risks in registry.",
            "activity": {"state": "finished",
                         "last_activity": "gate output re-read"},
            "kill_criteria": {"tested": ["subset"], "killed": [],
                              "untested": ["whole project"]},
            "settings_verified": True,
            "same_tasks_and_seeds": True,
            "stratified_order": True,
            "contamination_status": "provider rows; no in-agent rows",
        },
    }


class IncidentProtocolTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.registry, cls.raw, cls.contents = load_real()

    def test_real_registry_valid_and_machine_controlled(self):
        summary = ip.validate_registry(self.registry, self.contents)
        self.assertGreaterEqual(summary["incidents"], 20)
        self.assertGreater(summary["controls"], summary["incidents"])

    def test_checklist_only_incident_rejected(self):
        registry = copy.deepcopy(self.registry)
        for control in registry["incidents"][0]["controls"]:
            control["kind"] = "checklist"
        with self.assertRaises(ip.ProtocolError):
            ip.validate_registry(registry, self.contents)

    def test_missing_evidence_path_rejected(self):
        registry = copy.deepcopy(self.registry)
        registry["incidents"][0]["controls"][0]["evidence_paths"] = [
            "tools/does_not_exist.py"]
        with self.assertRaises(ip.ProtocolError):
            ip.validate_registry(registry, self.contents)

    def test_full_review_passes(self):
        review = full_review(self.registry, self.raw,
                             ["README.md"], ["docs", "claim"])
        summary = ip.validate_incident_review(
            review, self.registry, self.raw, self.contents)
        self.assertIn("stale-wording-survived-correction",
                      summary["relevant_incident_ids"])
        self.assertIn("diff-match-completeness-fallacy",
                      summary["relevant_incident_ids"])

    def test_forgotten_relevant_incident_rejected(self):
        review = full_review(self.registry, self.raw,
                             ["README.md"], ["docs"])
        review["reviewed_incident_ids"].remove(
            "stale-wording-survived-correction")
        with self.assertRaises(ip.ProtocolError):
            ip.validate_incident_review(
                review, self.registry, self.raw, self.contents)

    def test_unchecked_control_rejected(self):
        review = full_review(self.registry, self.raw,
                             ["README.md"], ["docs"])
        review["checks"] = review["checks"][:-1]
        with self.assertRaises(ip.ProtocolError):
            ip.validate_incident_review(
                review, self.registry, self.raw, self.contents)

    def test_self_verification_rejected(self):
        review = full_review(self.registry, self.raw,
                             ["README.md"], ["docs"])
        review["independent_verifier"] = review["owner"]
        with self.assertRaises(ip.ProtocolError):
            ip.validate_incident_review(
                review, self.registry, self.raw, self.contents)

    def test_stale_registry_hash_rejected(self):
        review = full_review(self.registry, self.raw,
                             ["README.md"], ["docs"])
        review["registry_sha256"] = "0" * 64
        with self.assertRaises(ip.ProtocolError):
            ip.validate_incident_review(
                review, self.registry, self.raw, self.contents)

    def test_subset_cannot_claim_whole_project(self):
        review = full_review(self.registry, self.raw,
                             ["README.md"], ["docs"])
        review["completion_claim"]["scope"] = "whole_project"
        with self.assertRaises(ip.ProtocolError):
            ip.validate_incident_review(
                review, self.registry, self.raw, self.contents)

    def test_published_scope_needs_readback_and_ci(self):
        review = full_review(self.registry, self.raw,
                             ["README.md"], ["docs", "publish"])
        claim = review["completion_claim"]
        claim.update(scope="published", checked_files=520,
                     total_files=520)
        with self.assertRaises(ip.ProtocolError):
            ip.validate_incident_review(
                review, self.registry, self.raw, self.contents)
        claim.update(readback_commit="abc123", ci_conclusion="success")
        ip.validate_incident_review(
            review, self.registry, self.raw, self.contents)

    def test_measurement_needs_denominator_and_provider_separation(self):
        review = full_review(self.registry, self.raw,
                             ["runs/example.jsonl"], ["measurement"])
        del review["completion_claim"]["denominator"]
        with self.assertRaises(ip.ProtocolError):
            ip.validate_incident_review(
                review, self.registry, self.raw, self.contents)
        review = full_review(self.registry, self.raw,
                             ["runs/example.jsonl"], ["measurement"])
        review["completion_claim"]["provider_errors_separate"] = False
        with self.assertRaises(ip.ProtocolError):
            ip.validate_incident_review(
                review, self.registry, self.raw, self.contents)

    def test_prompt_change_triggers_leak_and_contradiction(self):
        relevant = [i["id"] for i in ip.relevant_incidents(
            self.registry, ["crates/engine-text/src/textgen.rs"],
            ["prompt", "code"])]
        self.assertIn("private-bookkeeping-leak-recurrence", relevant)
        self.assertIn("prompt-rules-contradiction", relevant)


if __name__ == "__main__":
    unittest.main(verbosity=2)
