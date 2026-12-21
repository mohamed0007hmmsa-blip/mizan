#!/usr/bin/env python3
"""Tests for the SHA-256 integrity seal and its publish-gate binding."""

import copy
import hashlib
import json
import multiprocessing
import os
import subprocess
import sys
import tempfile
import threading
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
        registry = {
            "schema_version": 1, "purpose": "test registry",
            "incidents": [{
                "id": "test-measurement", "date": "2026-12-20",
                "title": "Measured claim without denominator",
                "source": "test", "what_happened": "subset claimed whole",
                "root_cause": "no denominator",
                "triggers": ["measurement"],
                "controls": [{"id": "denominator",
                              "kind": "automated_gate",
                              "description": "denominator required",
                              "evidence_paths": ["runs/raw.jsonl"]}],
                "residual_risk": "judgement in text fields",
                "completion_rule": "subset is claimed as subset",
            }],
        }
        registry_bytes = (json.dumps(registry) + "\n").encode()
        contents["docs/INCIDENT_REGISTRY.json"] = registry_bytes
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
            "incident_review": {
                "registry_path": "docs/INCIDENT_REGISTRY.json",
                "registry_sha256": hashlib.sha256(
                    registry_bytes).hexdigest(),
                "owner": "worker-a",
                "independent_verifier": "verifier-b",
                "claim_types": ["measurement"],
                "file_patterns": ["README.md", "runs/*", "research/*",
                                  "lean/*", "lean-toolchain",
                                  "docs/INCIDENT_REGISTRY.json"],
                "reviewed_incident_ids": ["test-measurement"],
                "checks": [{"incident_id": "test-measurement",
                            "control_id": "denominator", "result": "pass",
                            "evidence_path": "runs/raw.jsonl",
                            "detail": "denominator checked"}],
                "completion_claim": {
                    "text": "Checked subset complete.",
                    "scope": "checked_subset",
                    "checked_files": len(contents),
                    "total_files": len(contents),
                    "failures": 0, "limits": "subset only",
                    "activity": {"state": "finished",
                                 "last_activity": "gate re-read"},
                    "denominator": "1/1", "settings": "test",
                    "provider_errors_separate": True,
                    "settings_verified": True,
                    "same_tasks_and_seeds": True,
                    "stratified_order": True,
                    "contamination_status": "synthetic test fixture",
                },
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


def make_run_bytes():
    rows = [
        {"id": "t1", "model": "m", "reply_verbatim": "abc",
         "verdict": 1.0, "content_error_rate": 0.0},
        {"id": "t2", "model": "m", "reply_verbatim": "xyz",
         "verdict": 0.0, "content_error_rate": 0.5},
        {"id": "t3", "model": "m", "error": "HTTP 503",
         "verdict": None},
    ]
    return ("\n".join(json.dumps(r) for r in rows) + "\n").encode()


class RunSealTests(unittest.TestCase):
    PATH = "runs/example-20261221.jsonl"

    def seal(self, data=None, kind="post-hoc"):
        return seal_mod.build_run_seal(
            make_run_bytes() if data is None else data,
            path=self.PATH, kind=kind,
            recorded_at_utc="2026-12-21T00:00:00Z")

    def test_run_seal_verifies_and_labels_kind(self):
        data = make_run_bytes()
        summary = seal_mod.verify_run_seal(self.seal(data), data,
                                           expected_path=self.PATH)
        self.assertEqual(summary["status"], "sealed-verified")
        self.assertEqual(summary["kind"], "post-hoc")
        self.assertEqual(summary["row_count"], 3)
        self.assertEqual(summary["reply_count"], 2)

    def test_consistent_reply_and_score_edit_detected(self):
        # The 2026-12-21 hole: rewrite reply AND score consistently.
        data = make_run_bytes()
        seal = self.seal(data)
        rows = [json.loads(line) for line in data.decode().splitlines()]
        rows[1]["reply_verbatim"] = "abc"
        rows[1]["verdict"] = 1.0
        rows[1]["content_error_rate"] = 0.0
        edited = ("\n".join(json.dumps(r) for r in rows)
                  + "\n").encode()
        with self.assertRaises(seal_mod.SealError):
            seal_mod.verify_run_seal(seal, edited,
                                     expected_path=self.PATH)

    def test_row_delete_reorder_insert_truncate_detected(self):
        data = make_run_bytes()
        seal = self.seal(data)
        lines = data.decode().splitlines()
        variants = {
            "delete": lines[:2],
            "reorder": [lines[1], lines[0], lines[2]],
            "insert": lines + [json.dumps(
                {"id": "t4", "model": "m", "reply_verbatim": "abc",
                 "verdict": 1.0, "content_error_rate": 0.0})],
            "duplicate": lines + [lines[0]],
        }
        for name, variant in variants.items():
            edited = ("\n".join(variant) + "\n").encode()
            with self.assertRaises(seal_mod.SealError, msg=name):
                seal_mod.verify_run_seal(seal, edited,
                                         expected_path=self.PATH)
        with self.assertRaises(seal_mod.SealError, msg="truncate"):
            seal_mod.verify_run_seal(seal, data[: len(data) // 2],
                                     expected_path=self.PATH)
        # A truncated/corrupt file cannot even be sealed silently.
        with self.assertRaises(seal_mod.SealError, msg="seal-truncated"):
            self.seal(data[: len(data) // 2])

    def test_seal_file_tampering_detected(self):
        data = make_run_bytes()
        seal = self.seal(data)
        # Relabel post-hoc as at-write, or edit a row digest, without
        # recomputing seal_sha256: detected.
        for mutate in (
                lambda s: s.update(kind="at-write"),
                lambda s: s["rows"][0].update(row_sha256="0" * 64),
                lambda s: s.update(row_count=99),
                lambda s: s.update(path="runs/other.jsonl")):
            tampered = copy.deepcopy(seal)
            mutate(tampered)
            with self.assertRaises(seal_mod.SealError):
                seal_mod.verify_run_seal(tampered, data,
                                         expected_path=self.PATH)
        # A seal presented for a different file: detected.
        with self.assertRaises(seal_mod.SealError):
            seal_mod.verify_run_seal(seal, data,
                                     expected_path="runs/other.jsonl")

    def test_rewriting_both_file_and_seal_is_open_boundary(self):
        # REFUTATION of any stronger claim: an attacker who rewrites
        # both the run file and its seal (recomputing digests) passes
        # this tool. Detection needs an external anchor for
        # seal_sha256. This test pins the boundary so it is never
        # silently overclaimed.
        rows = [json.loads(line)
                for line in make_run_bytes().decode().splitlines()]
        rows[1]["verdict"] = 1.0
        rows[1]["content_error_rate"] = 0.0
        edited = ("\n".join(json.dumps(r) for r in rows)
                  + "\n").encode()
        resealed = self.seal(edited)  # attacker recomputes everything
        summary = seal_mod.verify_run_seal(resealed, edited,
                                           expected_path=self.PATH)
        self.assertEqual(summary["status"], "sealed-verified")
        self.assertNotEqual(resealed["seal_sha256"],
                            self.seal()["seal_sha256"])

    def test_legacy_file_never_passes_as_sealed(self):
        result = seal_mod.classify_run_file(
            make_run_bytes(), None, expected_path=self.PATH)
        self.assertEqual(result["status"], "legacy-unsealed")
        self.assertNotIn("seal_sha256", result)

    def test_manifest_verifies_and_detects_tamper(self):
        data_a, data_b = make_run_bytes(), make_run_bytes()
        manifest = seal_mod.build_run_manifest(
            [self.seal(data_a),
             seal_mod.build_run_seal(
                 data_b, path="runs/other-20261221.jsonl",
                 kind="at-write",
                 recorded_at_utc="2026-12-21T00:00:00Z")],
            recorded_at_utc="2026-12-21T00:00:00Z")
        contents = {self.PATH: data_a,
                    "runs/other-20261221.jsonl": data_b}
        summary = seal_mod.verify_run_manifest(manifest, contents)
        self.assertEqual(summary["file_count"], 2)
        self.assertEqual(summary["row_count"], 6)
        tampered = dict(contents)
        tampered[self.PATH] = data_a.replace(b'"verdict": 0.0',
                                             b'"verdict": 1.0')
        with self.assertRaises(seal_mod.SealError):
            seal_mod.verify_run_manifest(manifest, tampered)
        edited_manifest = copy.deepcopy(manifest)
        edited_manifest["file_count"] = 99
        with self.assertRaises(seal_mod.SealError):
            seal_mod.verify_run_manifest(edited_manifest, contents)
        with self.assertRaises(seal_mod.SealError):
            seal_mod.build_run_manifest([self.seal(), self.seal()])



def _append_many(path, prefix, count):
    for i in range(count):
        seal_mod.append_sealed_row(
            path, {"id": f"{prefix}-{i}", "verdict": 1.0,
                   "reply_verbatim": "x"})


class AutoSealTests(unittest.TestCase):
    """At-write auto-sealing: append_sealed_row / write_sealed_rows.

    Attacks are simulated by direct byte manipulation (what a crash
    or tamperer leaves behind), never by trusting the helper's word.
    """

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.path = os.path.join(self._tmp.name, "out.jsonl")

    def tearDown(self):
        self._tmp.cleanup()

    def sidecar_seal(self):
        return json.loads(Path(self.path + ".seal.json").read_text())

    def inspect(self):
        seal = self.sidecar_seal() if os.path.exists(
            self.path + ".seal.json") else None
        return seal_mod.inspect_run_file(
            Path(self.path).read_bytes(), seal)

    def test_append_seals_at_write_including_provider_rows(self):
        summary = seal_mod.append_sealed_row(
            self.path, {"id": "t1", "verdict": 1.0,
                        "reply_verbatim": "abc",
                        "content_error_rate": 0.0})
        self.assertEqual(summary["kind"], "at-write")
        self.assertEqual(summary["status"], "sealed-verified")
        # Provider-error row: sealed exactly like a scored row;
        # no-data stays no-data (verdict null preserved).
        summary = seal_mod.append_sealed_row(
            self.path, {"id": "t2", "error": "HTTP 503",
                        "verdict": None})
        self.assertEqual(summary["row_count"], 2)
        self.assertEqual(summary["segments"],
                         [{"kind": "at-write", "row_start": 0,
                           "row_end": 2,
                           "chain_head_sha256":
                               summary["chain_head_sha256"]}])
        rows = [json.loads(line)
                for line in Path(self.path).read_text().splitlines()]
        self.assertIsNone(rows[1]["verdict"])
        self.assertEqual(self.inspect()["status"], "sealed-verified")

    def test_resume_append_chains_on_verified_seal(self):
        seal_mod.append_sealed_row(self.path, {"id": "t1", "verdict": 0.0})
        first = self.sidecar_seal()
        summary = seal_mod.append_sealed_row(
            self.path, {"id": "t2", "verdict": 1.0})
        self.assertEqual(summary["row_count"], 2)
        self.assertNotEqual(summary["seal_sha256"],
                            first["seal_sha256"])
        self.assertEqual(self.inspect()["row_count"], 2)

    def test_legacy_append_refused_then_mixed_after_posthoc_seal(self):
        Path(self.path).write_bytes(make_run_bytes())  # 3 legacy rows
        before = Path(self.path).read_bytes()
        with self.assertRaises(seal_mod.SealError):
            seal_mod.append_sealed_row(self.path, {"id": "t4"})
        self.assertEqual(Path(self.path).read_bytes(), before)
        self.assertFalse(os.path.exists(self.path + ".seal.json"))
        # Explicit operator act: post-hoc seal the history. Appends
        # then chain as mixed; old rows stay post-hoc forever.
        seal = seal_mod.build_run_seal(before, path="out.jsonl",
                                       kind="post-hoc")
        Path(self.path + ".seal.json").write_text(json.dumps(seal))
        summary = seal_mod.append_sealed_row(
            self.path, {"id": "t4", "verdict": 1.0})
        self.assertEqual(summary["kind"], "mixed")
        self.assertEqual(
            [(s["kind"], s["row_start"], s["row_end"])
             for s in summary["segments"]],
            [("post-hoc", 0, 3), ("at-write", 3, 4)])
        summary = seal_mod.append_sealed_row(
            self.path, {"id": "t5", "verdict": 0.0})
        self.assertEqual(
            [(s["kind"], s["row_start"], s["row_end"])
             for s in summary["segments"]],
            [("post-hoc", 0, 3), ("at-write", 3, 5)])
        # Tampering either segment is detected.
        data = Path(self.path).read_bytes()
        for edited in (data.replace(b'"verdict": 0.0',
                                     b'"verdict": 1.0', 1),
                       data.replace(b'"id": "t5"', b'"id": "tX"')):
            with self.assertRaises(seal_mod.SealError):
                seal_mod.inspect_run_file(edited, self.sidecar_seal())

    def test_crash_whole_row_tail_is_labelled_partial_and_refused(self):
        seal_mod.append_sealed_row(self.path, {"id": "t1", "verdict": 1.0})
        # Crash after row fsync, before seal replace: one whole
        # unsealed row after the sealed prefix.
        with open(self.path, "a") as handle:
            handle.write(json.dumps({"id": "t2", "verdict": 1.0}) + "\n")
        result = self.inspect()
        self.assertEqual(result["status"],
                         "sealed-prefix-plus-unsealed-tail")
        self.assertEqual(result["sealed_row_count"], 1)
        self.assertEqual(result["unsealed_tail_rows"], 1)
        self.assertEqual(result["unsealed_tail_state"], "whole-rows")
        before = Path(self.path).read_bytes()
        with self.assertRaises(seal_mod.SealError):
            seal_mod.append_sealed_row(self.path, {"id": "t3"})
        self.assertEqual(Path(self.path).read_bytes(), before)

    def test_crash_partial_line_tail_is_labelled_partial(self):
        seal_mod.append_sealed_row(self.path, {"id": "t1", "verdict": 1.0})
        with open(self.path, "a") as handle:
            handle.write('{"id": "t2", "verd')  # torn mid-row write
        result = self.inspect()
        self.assertEqual(result["status"],
                         "sealed-prefix-plus-unsealed-tail")
        self.assertEqual(result["unsealed_tail_state"], "partial-line")
        with self.assertRaises(seal_mod.SealError):
            seal_mod.append_sealed_row(self.path, {"id": "t3"})

    def test_append_after_tamper_or_seal_deletion_refused(self):
        seal_mod.append_sealed_row(
            self.path, {"id": "t1", "verdict": 0.0,
                        "reply_verbatim": "xyz",
                        "content_error_rate": 0.5})
        # Consistent reply+score edit, then resume attempt.
        data = Path(self.path).read_bytes().replace(
            b'"reply_verbatim": "xyz"', b'"reply_verbatim": "abc"'
        ).replace(b'"verdict": 0.0', b'"verdict": 1.0').replace(
            b'"content_error_rate": 0.5', b'"content_error_rate": 0.0')
        Path(self.path).write_bytes(data)
        with self.assertRaises(seal_mod.SealError):
            seal_mod.inspect_run_file(data, self.sidecar_seal())
        with self.assertRaises(seal_mod.SealError):
            seal_mod.append_sealed_row(self.path, {"id": "t2"})
        self.assertEqual(Path(self.path).read_bytes(), data)
        # Seal deletion: file is legacy again, never silently
        # resealed by an append.
        os.unlink(self.path + ".seal.json")
        self.assertEqual(self.inspect()["status"], "legacy-unsealed")
        with self.assertRaises(seal_mod.SealError):
            seal_mod.append_sealed_row(self.path, {"id": "t2"})
        self.assertEqual(Path(self.path).read_bytes(), data)

    def test_deleted_run_file_and_corrupt_sidecar_refused(self):
        seal_mod.append_sealed_row(self.path, {"id": "t1", "verdict": 1.0})
        os.unlink(self.path)
        with self.assertRaises(seal_mod.SealError):
            seal_mod.append_sealed_row(self.path, {"id": "t2"})
        self.assertFalse(os.path.exists(self.path))
        Path(self.path).write_bytes(make_run_bytes())
        Path(self.path + ".seal.json").write_text("{not json")
        with self.assertRaises(seal_mod.SealError):
            seal_mod.append_sealed_row(self.path, {"id": "t4"})
        self.assertEqual(Path(self.path).read_bytes(), make_run_bytes())

    def test_segment_forgery_detected(self):
        Path(self.path).write_bytes(make_run_bytes())
        seal = seal_mod.build_run_seal(make_run_bytes(),
                                       path="out.jsonl",
                                       kind="post-hoc")
        Path(self.path + ".seal.json").write_text(json.dumps(seal))
        seal_mod.append_sealed_row(self.path, {"id": "t4", "verdict": 1.0})
        forged = self.sidecar_seal()
        # Move the boundary so one post-hoc row claims at-write, and
        # recompute seal_sha256 -- but not the segment chain heads.
        forged["segments"][0]["row_end"] = 2
        forged["segments"][1]["row_start"] = 2
        forged["seal_sha256"] = seal_mod.sha256_hex(seal_mod.canonical(
            {k: v for k, v in forged.items() if k != "seal_sha256"}))
        with self.assertRaises(seal_mod.SealError):
            seal_mod.verify_run_seal(
                forged, Path(self.path).read_bytes())
        # Kind/segments disagreement and segment-less mixed refuse
        # at build time.
        with self.assertRaises(seal_mod.SealError):
            seal_mod.build_run_seal(make_run_bytes(), path="out.jsonl",
                                    kind="mixed")
        with self.assertRaises(seal_mod.SealError):
            seal_mod.build_run_seal(
                make_run_bytes(), path="out.jsonl", kind="at-write",
                segments=[{"kind": "post-hoc", "row_start": 0,
                           "row_end": 3}])

    def test_concurrent_writers_serialize(self):
        threads = [threading.Thread(target=_append_many,
                                     args=(self.path, f"th{n}", 10))
                   for n in range(4)]
        for thread in threads:
            thread.start()
        for thread in threads:
            thread.join()
        ctx = multiprocessing.get_context("fork")
        procs = [ctx.Process(target=_append_many,
                             args=(self.path, f"pr{n}", 15))
                 for n in range(2)]
        for proc in procs:
            proc.start()
        for proc in procs:
            proc.join()
            self.assertEqual(proc.exitcode, 0)
        result = self.inspect()
        self.assertEqual(result["status"], "sealed-verified")
        self.assertEqual(result["row_count"], 70)
        ids = [json.loads(line)["id"]
               for line in Path(self.path).read_text().splitlines()]
        self.assertEqual(len(set(ids)), 70)

    def test_write_sealed_rows_prep_semantics(self):
        summary = seal_mod.write_sealed_rows(
            self.path, [{"id": "p1", "prompt": "a"}])
        self.assertEqual(summary["kind"], "at-write")
        summary = seal_mod.write_sealed_rows(
            self.path, [{"id": "p1", "prompt": "b"},
                        {"id": "p2", "prompt": "c"}])
        self.assertEqual(summary["row_count"], 2)
        # Legacy and post-hoc files are never overwritten silently.
        legacy = os.path.join(self._tmp.name, "legacy.jsonl")
        Path(legacy).write_bytes(make_run_bytes())
        with self.assertRaises(seal_mod.SealError):
            seal_mod.write_sealed_rows(legacy, [{"id": "p1"}])
        self.assertEqual(Path(legacy).read_bytes(), make_run_bytes())
        seal = seal_mod.build_run_seal(make_run_bytes(),
                                       path="legacy.jsonl",
                                       kind="post-hoc")
        Path(legacy + ".seal.json").write_text(json.dumps(seal))
        with self.assertRaises(seal_mod.SealError):
            seal_mod.write_sealed_rows(legacy, [{"id": "p1"}])
        self.assertEqual(Path(legacy).read_bytes(), make_run_bytes())

    def test_cli_verify_run_sidecar_discovery_and_exit_codes(self):
        root = Path(self._tmp.name)
        (root / "runs").mkdir()
        target = root / "runs" / "x.jsonl"
        seal_mod.append_sealed_row(
            target, {"id": "t1", "verdict": 1.0,
                     "reply_verbatim": "abc"})
        cli = [sys.executable,
               str(Path(__file__).resolve().parent
                   / "integrity_seal.py"),
               "verify-run", "--root", str(root),
               "--file", "runs/x.jsonl"]
        run = subprocess.run(cli, capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertIn('"kind": "at-write"', run.stdout)
        with open(target, "a") as handle:  # crash tail
            handle.write(json.dumps({"id": "t2"}) + "\n")
        run = subprocess.run(cli, capture_output=True, text=True)
        self.assertEqual(run.returncode, 4, run.stdout + run.stderr)
        self.assertIn("sealed-prefix-plus-unsealed-tail", run.stdout)
        data = target.read_bytes().splitlines()[0] + b"\n"
        target.write_bytes(data.replace(b'"verdict": 1.0',
                                        b'"verdict": 0.0'))
        run = subprocess.run(cli, capture_output=True, text=True)
        self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
        os.unlink(str(target) + ".seal.json")
        run = subprocess.run(cli, capture_output=True, text=True)
        self.assertEqual(run.returncode, 3, run.stdout + run.stderr)
        self.assertIn("legacy-unsealed", run.stdout)

    def test_rewriting_file_and_sidecar_is_open_boundary(self):
        # REFUTATION pin for auto-seal: rewriting BOTH the run file
        # and its sidecar seal (recomputing digests, even relabelling
        # provenance) passes locally. Detection needs the external
        # anchor for seal_sha256 at publish; stated, never hidden.
        seal_mod.append_sealed_row(
            self.path, {"id": "t1", "verdict": 0.0,
                        "reply_verbatim": "xyz"})
        edited = Path(self.path).read_bytes().replace(
            b'"verdict": 0.0', b'"verdict": 1.0')
        Path(self.path).write_bytes(edited)
        forged = seal_mod.build_run_seal(edited, path="out.jsonl",
                                         kind="at-write")
        Path(self.path + ".seal.json").write_text(json.dumps(forged))
        self.assertEqual(self.inspect()["status"], "sealed-verified")


if __name__ == "__main__":
    unittest.main(verbosity=2)
