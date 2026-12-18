"""Regression test for the rebuild-8 Mercury driver
(runs/mercury_rebuilt_rebuild8_run.py).

Bug: the grid-is-None branch of run_write() set engine_score and
my_score but NOT score_agreement, so runs/mercury-rebuilt-
REBUILD8-20261210.jsonl row 1 (WRITE 301: engine 0.0 / mine 0.0)
carries no score_agreement field while every other row does.

Rule under test: EVERY record run_write writes must carry a
score_agreement field — True/False where both scores exist and are
comparable, None where no comparable scores exist (leak / error /
empty reply), with the reason recorded in score_agreement_reason.

No live model calls: call_mercury is stubbed in every case.
"""
import importlib.util
import json
import tempfile
import unittest
from pathlib import Path

from engine import verify
from engine.drawing import generate_task

DRIVER = Path(__file__).resolve().parents[1] / "runs" / "mercury_rebuilt_rebuild8_run.py"


def load_driver():
    spec = importlib.util.spec_from_file_location("mercury_rebuild8_driver", DRIVER)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class TestMercuryDriverScoreAgreement(unittest.TestCase):
    def setUp(self):
        self.mod = load_driver()
        self.tmp = tempfile.TemporaryDirectory()
        self.mod.OUT = str(Path(self.tmp.name) / "out.jsonl")
        self.task = generate_task(seed=301, width=5, height=5)
        self.assertTrue(self.task.unique)

    def tearDown(self):
        self.tmp.cleanup()

    def _written_records(self):
        p = Path(self.mod.OUT)
        self.assertTrue(p.exists(), "driver wrote no output file")
        return [json.loads(line) for line in p.read_text().splitlines() if line.strip()]

    def _run_with_stub(self, stub_text=None, stub_error=None, leak=False):
        if stub_error is not None:
            resp = {"error": stub_error}
        else:
            resp = {"text": stub_text or ""}
        self.mod.call_mercury = lambda prompt: dict(resp)
        if leak:
            self.mod.leak_check = lambda prompt, task: {"leaked": True, "hits": ["stubbed leak"]}
        return self.mod.run_write(self.task, "WRITE", 301, 5, 5)

    def test_grid_present_has_agreement_true(self):
        ideal = "\n".join(verify.format_drawing(self.task.ideal))
        rec = self._run_with_stub(stub_text=ideal)
        self.assertIn("score_agreement", rec)
        self.assertEqual(rec["engine_score"], 1.0)
        self.assertEqual(rec["my_score"], 1.0)
        self.assertIs(rec["score_agreement"], True)

    def test_grid_none_has_agreement(self):
        # WRITE 301 regression: no parseable grid, both scores 0.0 —
        # the field must still be present (was missing in the live run).
        rec = self._run_with_stub(stub_text="I cannot draw this.")
        self.assertIn("score_agreement", rec)
        self.assertEqual(rec["engine_score"], 0.0)
        self.assertEqual(rec["my_score"], 0.0)
        self.assertIs(rec["score_agreement"], True)

    def test_empty_reply_has_agreement_null(self):
        rec = self._run_with_stub(stub_text="")
        self.assertIn("score_agreement", rec)
        self.assertIsNone(rec["engine_score"])
        self.assertIsNone(rec["my_score"])
        self.assertIsNone(rec["score_agreement"])
        self.assertIn("score_agreement_reason", rec)

    def test_error_reply_has_agreement_null(self):
        rec = self._run_with_stub(stub_error="HTTP Error 500: boom")
        self.assertIn("score_agreement", rec)
        self.assertIsNone(rec["engine_score"])
        self.assertIsNone(rec["my_score"])
        self.assertIsNone(rec["score_agreement"])
        self.assertIn("score_agreement_reason", rec)

    def test_leak_has_agreement_null(self):
        rec = self._run_with_stub(stub_text="never sent", leak=True)
        self.assertIn("score_agreement", rec)
        self.assertIsNone(rec["engine_score"])
        self.assertIsNone(rec["my_score"])
        self.assertIsNone(rec["score_agreement"])
        self.assertIn("score_agreement_reason", rec)
        self.assertNotIn("raw_response", rec)

    def test_every_written_record_carries_score_agreement(self):
        ideal = "\n".join(verify.format_drawing(self.task.ideal))
        self._run_with_stub(stub_text=ideal)
        self._run_with_stub(stub_text="no grid here")
        self._run_with_stub(stub_text="")
        self._run_with_stub(stub_error="helper exception: boom")
        records = self._written_records()
        self.assertEqual(len(records), 4)
        for r in records:
            self.assertIn("score_agreement", r,
                          f"record missing score_agreement: kind={r.get('kind')} seed={r.get('seed')} error={r.get('error')}")
            if r["score_agreement"] is None:
                self.assertIn("score_agreement_reason", r)


if __name__ == "__main__":
    unittest.main()
