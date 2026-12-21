#!/usr/bin/env python3
"""Tests for k_remaining_local_audit (synthetic trees only)."""

import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import k_remaining_local_audit as audit


class ArmLabelTests(unittest.TestCase):
    def test_counts_rows_and_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            run_dir = Path(tmp)
            (run_dir / "a.jsonl").write_text(
                '{"id": 1, "arm": "check-only"}\n{"id": 2, "arm": "full"}\n',
                encoding="utf-8",
            )
            (run_dir / "b.jsonl").write_text(
                '{"id": 1, "note": "UNDERDETERMINED"}\n', encoding="utf-8"
            )
            result = audit.count_arm_labels([run_dir])
            self.assertEqual(result["_jsonl_files_scanned"], 2)
            self.assertEqual(result["check_only"], {"files": 1, "rows": 1})
            self.assertEqual(result["underdetermined"], {"files": 1, "rows": 1})
            self.assertEqual(result["rules_only"], {"files": 0, "rows": 0})

    def test_missing_dir_is_zero_not_error(self):
        result = audit.count_arm_labels([Path("/nonexistent-xyz")])
        self.assertEqual(result["_jsonl_files_scanned"], 0)
        self.assertEqual(result["check_only"]["rows"], 0)


class OverlapTests(unittest.TestCase):
    def test_valid_scored_excludes_errors_and_empty(self):
        rows = [
            {"id": 1, "verdict": 1.0, "reply_verbatim": "x"},
            {"id": 2, "verdict": 0.0, "reply_verbatim": "  "},
            {"id": 3, "verdict": 0.0, "reply_verbatim": "y", "error": "503"},
            {"id": 4, "reply_verbatim": "z"},
        ]
        self.assertEqual(audit.valid_scored_ids(rows), {"1"})


class StructFieldTests(unittest.TestCase):
    def test_private_and_public_fields(self):
        source = (
            "pub struct Puzzle {\n"
            "    pub n: usize,\n"
            "    a: Vec<u64>,\n"
            "}\n"
        )
        self.assertEqual(
            audit.struct_fields(source, "Puzzle"),
            ["pub n: usize,", "a: Vec<u64>,"],
        )
        self.assertEqual(audit.struct_fields(source, "Missing"), [])


class TaskFieldTests(unittest.TestCase):
    def test_nested_keys(self):
        with tempfile.TemporaryDirectory() as tmp:
            run_dir = Path(tmp)
            (run_dir / "tasks.json").write_text(
                json.dumps({"tasks": [{"id": 1, "coupling": 2}]}),
                encoding="utf-8",
            )
            result = audit.task_field_audit([run_dir])
            self.assertEqual(result["task_json_files_scanned"], 1)
            self.assertEqual(result["files_with_key"], {"coupling": 1})


if __name__ == "__main__":
    unittest.main()
