#!/usr/bin/env python3
"""Regression tests: distort seed-selection policy (2026-12-21).

Known refusal classes (ineligible dataset entry, certificate
refusal, worked-example leak) advance the seed by a fixed
+1000 step and are recorded; unknown errors fail closed and
are never reseeded past. Run:
python3 runs/test_distort_ladder_seed_policy.py
"""
import importlib.util
import os

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location(
    "distort_ladder", os.path.join(HERE, "distort_ladder_20261218.py"))
ladder = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ladder)

PARAMS = {"mode": "insert", "languages": "en"}


def fake_gen(refusals):
    """refusals: {seed: error message}; other seeds succeed."""
    def gen(name, seed, params):
        if seed in refusals:
            raise RuntimeError(refusals[seed])
        return {"extension": name, "seed": seed, "params": params}
    return gen


def test_no_refusal_no_skip():
    g, seed, record = ladder.gen_with_seed_policy(
        "noise-distort-letter", 93100, PARAMS, gen_fn=fake_gen({}))
    assert seed == 93100 and g["seed"] == 93100
    assert record == {"policy": "advance-1000-recorded-v1",
                      "requested_seed": 93100, "skipped": []}


def test_known_refusals_recorded_fixed_step():
    refusals = {
        234: "gen: one-letter distortion needs at least two alphabetic words",
        1234: 'error: task refused admission to measurement: prompt '
              'contains engine-private metadata "plain_question"',
        2234: "worked example would leak the plain question",
    }
    g, seed, record = ladder.gen_with_seed_policy(
        "noise-distort-letter", 234, PARAMS, gen_fn=fake_gen(refusals))
    assert seed == 3234 and g["seed"] == 3234
    assert [s["seed"] for s in record["skipped"]] == [234, 1234, 2234]
    assert [s["refusal_class"] for s in record["skipped"]] == [
        "ineligible-entry", "certificate-refusal", "example-leak-refusal"]
    assert all(s["reason"] for s in record["skipped"])
    assert record["requested_seed"] == 234


def test_unknown_error_fails_closed():
    try:
        ladder.gen_with_seed_policy(
            "noise-distort-letter", 1, PARAMS,
            gen_fn=fake_gen({1: "gen: binary exploded"}))
    except RuntimeError as e:
        assert "binary exploded" in str(e)
    else:
        raise AssertionError("unknown error was reseeded past")


def test_exhaustion_is_loud():
    refusals = {1000 * i: "one-letter distortion needs at least two "
               "alphabetic words" for i in range(200)}
    try:
        ladder.gen_with_seed_policy(
            "noise-distort-letter", 0, PARAMS, gen_fn=fake_gen(refusals))
    except RuntimeError as e:
        assert "exhausted 100 attempts" in str(e)
    else:
        raise AssertionError("exhaustion did not raise")


def test_deterministic():
    refusals = {234: "one-letter distortion needs at least two "
                "alphabetic words"}
    first = ladder.gen_with_seed_policy(
        "noise-distort-letter", 234, PARAMS, gen_fn=fake_gen(refusals))
    second = ladder.gen_with_seed_policy(
        "noise-distort-letter", 234, PARAMS, gen_fn=fake_gen(refusals))
    assert first == second


if __name__ == "__main__":
    tests = [(name, fn) for name, fn in sorted(globals().items())
             if name.startswith("test_")]
    for name, fn in tests:
        fn()
        print(f"ok {name}")
    print(f"{len(tests)}/{len(tests)} passed")
