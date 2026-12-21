#!/usr/bin/env python3
"""Regression test: provider failure stops the Sol runner, no retry.

Incident 2026-12-20 wave 2: the relay returned HTTP 503 for every
call and the driver retried each of 108 tasks twice, writing 109
provider-error rows instead of stopping. Provider failure (429,
quota, 502/503/504 outage) must stop the run immediately: one call,
one provider-error row, remaining tasks unrun (no-data, not zeros).
A non-provider transient error still gets its single retry.

Run: python3 runs/test_sol_all_branches_runner.py
"""
import importlib.util
import json
import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location(
    "sol_runner", os.path.join(HERE, "sol_all_branches_20261220.py"))
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)


def make_tasks(n):
    return [{"id": f"t-{i}", "branch": "noise-channel", "extension": "x",
             "seed": 1, "params": {}, "level": None, "prompt": "p",
             "prompt_sha256": "0" * 64, "certificate_method": "c",
             "checker_id": "k", "answer_domain": "text",
             "equivalence": "exact-ideal"} for i in range(n)]


def run_with(fake_call, n_tasks=5):
    calls = []

    def counting_call(prompt):
        calls.append(prompt)
        return fake_call(len(calls))

    with tempfile.TemporaryDirectory() as td:
        tasks_path = os.path.join(td, "tasks.json")
        out_path = os.path.join(td, "out.jsonl")
        with open(tasks_path, "w") as f:
            json.dump(make_tasks(n_tasks), f)
        old = (runner.TASKS, runner.OUT, runner.call_model, runner.score)
        runner.TASKS, runner.OUT = tasks_path, out_path
        runner.call_model = counting_call
        runner.score = lambda t, a: {"verdict": 1.0,
                                     "content_error_rate": 0.0,
                                     "form_error_rate": 0.0}
        try:
            runner.run(max_workers=1)
        finally:
            runner.TASKS, runner.OUT, runner.call_model, runner.score = old
        rows = []
        if os.path.exists(out_path):
            rows = [json.loads(line) for line in open(out_path) if line.strip()]
    return calls, rows


def test_provider_503_stops_without_retry():
    def always_503(_n):
        raise RuntimeError(
            'HTTP Error 503: {"error":{"message":"Service temporarily '
            'unavailable","type":"api_error"}}')
    calls, rows = run_with(always_503, n_tasks=5)
    assert len(calls) == 1, f"expected 1 call, got {len(calls)}"
    assert len(rows) == 1, f"expected 1 provider-error row, got {len(rows)}"
    assert rows[0]["verdict"] is None and "503" in rows[0]["error"]


def test_rate_limit_stops_without_retry():
    def always_429(_n):
        raise RuntimeError("HTTP Error 429: rate limit exceeded")
    calls, rows = run_with(always_429, n_tasks=5)
    assert len(calls) == 1 and len(rows) == 1 and rows[0]["verdict"] is None


def test_transient_error_retries_once_then_succeeds():
    def flaky(n):
        if n == 1:
            raise RuntimeError("non-json rc=1 out= err=")
        return "answer", {"model": "gpt-6.1-sol",
                          "finish_reason": "completed", "usage": {}}
    calls, rows = run_with(flaky, n_tasks=2)
    assert len(calls) == 3, f"expected retry + second task, got {len(calls)}"
    scored = [r for r in rows if r.get("verdict") == 1.0]
    assert len(scored) == 2, rows


def test_classifier():
    assert runner.is_provider_failure("HTTP Error 503: unavailable")
    assert runner.is_provider_failure("quota exceeded")
    assert runner.is_provider_failure("502 Bad Gateway")
    assert not runner.is_provider_failure("non-json rc=1")
    assert not runner.is_provider_failure("scorer exploded")


if __name__ == "__main__":
    test_provider_503_stops_without_retry()
    print("ok provider 503 stops, no retry, remaining tasks unrun")
    test_rate_limit_stops_without_retry()
    print("ok rate limit stops, no retry")
    test_transient_error_retries_once_then_succeeds()
    print("ok transient non-provider error retries once")
    test_classifier()
    print("ok provider-failure classifier")
    print("4/4 passed")
