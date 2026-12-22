#!/usr/bin/env python3
"""Tests for independent_reproduction harness invariants.

Fast subset only (the full harness re-scores ~470 saved replies
through the engine CLI and takes ~90s; it is run manually twice for
the determinism check, not inside this suite).
Run: python3 -m pytest tools/test_independent_reproduction.py -q
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import independent_reproduction as ir


def test_provider_errors_never_in_denominator():
    rows = [
        {"id": "a", "verdict": 1, "content_error_rate": 0.0,
         "form_error_rate": 0.0, "reply_verbatim": "x"},
        {"id": "b", "error": "HTTP 503", "verdict": None},
        {"id": "c", "reply_verbatim": "raw only"},
    ]
    scored, errors, raw, disagree = ir.dedupe_scored(rows)
    assert list(scored) == ["a"] and errors == 1 and raw == 1
    assert disagree == []


def test_duplicate_scored_rows_must_agree():
    base = {"id": "a", "verdict": 0, "content_error_rate": 0.5,
            "form_error_rate": 0.0, "reply_verbatim": "x"}
    scored, _, _, disagree = ir.dedupe_scored([base, dict(base)])
    assert len(scored) == 1 and disagree == []
    tampered = dict(base, verdict=1, content_error_rate=0.0)
    _, _, _, disagree = ir.dedupe_scored([base, tampered])
    assert disagree == ["a"]


def test_compare_scores_unexplained_and_explained():
    rec = {"verdict": 1.0, "content_error_rate": 0.0,
           "form_error_rate": 0.0}
    cur = {"verdict": 0.0, "content_error_rate": 0.5,
           "form_error_rate": 0.0}
    assert ir.compare_scores(rec, cur, None, []) == "UNEXPLAINED"
    assert ir.compare_scores(rec, rec, None, []) == "match"
    assert ir.compare_scores(rec, cur, rec, ["known-bug"]) \
        == "explained:known-bug"


def test_missing_form_field_cannot_disagree():
    # READ 2026-12-18 rows never recorded form_error_rate.
    rec = {"verdict": 1.0, "content_error_rate": 0.0}
    cur = {"verdict": 1.0, "content_error_rate": 0.0,
           "form_error_rate": 0.0}
    assert ir.compare_scores(rec, cur, None, []) == "match"
    agg = ir.aggregate([(1.0, 0.0, None), (0.0, 1.0, None)])
    assert agg["mean_form_error"] is None and agg["form_recorded_n"] == 0
    assert agg["strict"] == 1 and agg["content_perfect"] == 1


def test_plain_extra_ink_rule():
    task = {"ideal_rows": ["..", ".."], "width": 2, "height": 2}
    old = ir.score_plain(task, "..\n..\nXX", count_extra_ink=False)
    new = ir.score_plain(task, "..\n..\nXX", count_extra_ink=True)
    assert old["content_error_rate"] == 0.0
    assert new["content_error_rate"] > 0.0
    assert old["verdict"] == new["verdict"] == 0.0


def test_empty_reply_is_scored_not_dropped():
    task = {"ideal_rows": ["ab", "cd"], "width": 2, "height": 2}
    s = ir.score_plain(task, "", count_extra_ink=True)
    assert s["verdict"] == 0.0 and s["content_error_rate"] == 1.0


def test_regen_one_current_task_identity():
    tasks = {t["id"]: t for t in ir.load_json(
        "current-retest-battery-20261220.json")}
    r = ir.regen_spatial_task(tasks["sym25"])
    assert r["status"] == "regenerated"
    # Ideal/rules/description must not move. Prompt identity
    # legitimately broke after 2026-12-20: the fairness reform
    # appended the exact ANSWER FORM tail (verified 2026-12-22:
    # the only diff on sym25 is that tail; rules text above it
    # is byte-identical). Pin the break, never hide it.
    assert r["ideal_identical"]
    assert r["prompt_identical"] is False
    assert r["rules_identical"] and r["description_identical"]
    # Semantic inputs are absent from the saved task file: labelled,
    # never guessed.
    r2 = ir.regen_spatial_task(tasks["sem_arith"])
    assert r2["status"] == "non-regenerable-from-task-file"


def test_permuted_bug_detected_in_saved_battery():
    tasks = {t["id"]: t for t in ir.load_json(
        "final-rust-battery-20261218.json")}
    r = ir.regen_spatial_task(tasks["perm_sym25m"])
    assert r["saved_prompt_was_unpermuted"] is True
    assert r["ideal_identical"] is True
    assert r["prompt_identical"] is False


def test_semantic_spec_regenerates_from_saved_inputs():
    tasks = {t["id"]: t for t in ir.load_json(
        "current-retest-battery-20261220.json")}
    specs = {"sem_arith": {"kind": "arithmetic", "a": 47, "b": 58,
                           "op": "+"},
             "sem_glyph_ya": {"kind": "glyph", "ch": "ي"},
             "sem_word": {"kind": "word", "word": "CODE"}}
    for tid, spec in specs.items():
        task = dict(tasks[tid], semantic_spec=spec)
        r = ir.regen_spatial_task(task)
        assert r["status"] == "regenerated", (tid, r)
        assert r["ideal_identical"] and r["prompt_identical"], tid
        assert r["answer_text_identical"], tid
        # The spec is engine-private file data: it must not leak into
        # the model-visible prompt, and neither may TASK/SEED.
        assert "semantic_spec" not in task["prompt"]
        assert "TASK " not in task["prompt"]
        assert "SEED " not in task["prompt"]


def test_semantic_spec_wrong_missing_invalid_inputs():
    tasks = {t["id"]: t for t in ir.load_json(
        "current-retest-battery-20261220.json")}
    # Wrong inputs regenerate a different task: mismatch, not a pass.
    wrong = dict(tasks["sem_arith"], semantic_spec={
        "kind": "arithmetic", "a": 48, "b": 58, "op": "+"})
    r = ir.regen_spatial_task(wrong)
    assert r["status"] == "regenerated"
    assert r["ideal_identical"] is False
    assert r["prompt_identical"] is False
    # Missing spec (historical batteries): labelled, never guessed.
    r = ir.regen_spatial_task(tasks["sem_word"])
    assert r["status"] == "non-regenerable-from-task-file"
    # Invalid specs fail closed: unknown kind, missing field, extra
    # field, unsupported op, bool-as-int.
    for spec in ({"kind": "nope"},
                 {"kind": "arithmetic", "a": 47, "op": "+"},
                 {"kind": "word", "word": "CODE", "seed": 1},
                 {"kind": "arithmetic", "a": 47, "b": 58, "op": "/"},
                 {"kind": "arithmetic", "a": True, "b": 58, "op": "+"},
                 {"kind": "glyph", "ch": ""},
                 "not-an-object"):
        task = dict(tasks["sem_arith"], semantic_spec=spec)
        r = ir.regen_spatial_task(task)
        assert r["status"] == "refused-by-current-gate", (spec, r)


def test_tamper_tests_all_detected():
    tests = ir.tamper_tests()
    assert len(tests) == 11
    assert all(t["detected"] for t in tests.values()), tests


def test_sol_two_waves_saved_shape():
    # Re-measured 2026-12-22: wave 2 landed in the same file
    # (543 rows = 216 scored + 109 provider-error + 218 raw
    # unscored duplicates); strict 129/216 across both waves.
    rows, bad = ir.load_jsonl("sol-all-branches-20261220.jsonl")
    scored, errors, raw, disagree = ir.dedupe_scored(rows)
    assert bad == 0 and len(scored) == 216 and errors == 109
    assert raw == 218 and disagree == []
    assert sum(1 for r in scored.values() if r["verdict"] == 1) == 129



def _saved_extension_task():
    """Historical noise task + ideal/spec/hashes as new writers save."""
    noise = ir.load_json("noise-ladder-tasks-20261218.json")[0]
    ok, g = ir.cli(["extension", "gen", "--name", noise["extension"],
                    "--seed", str(noise["seed"])] +
                   [x for k in sorted(noise["params"])
                    for x in ("--param", f"{k}={noise['params'][k]}")])
    assert ok, g
    return noise, g, dict(
        noise, ideal=g["ideal"],
        ideal_sha256=ir.sha256_text(g["ideal"]),
        prompt_sha256=ir.sha256_text(noise["prompt"]),
        extension_spec={"extension": noise["extension"],
                        "seed": noise["seed"],
                        "params": noise["params"]},
        equivalence=g["equivalence"])


def test_extension_ideal_spec_saved_and_verified():
    noise, g, saved = _saved_extension_task()
    r = ir.regen_extension_task(saved)
    assert r["status"] == "regenerated"
    assert r["ideal_saved"] is True and r["ideal_identical"] is True
    assert r["ideal_sha256_identical"] is True
    assert r["prompt_sha256_identical"] is True
    assert r["equivalence_identical"] is True
    assert r["ideal_scores_1"] is True and r["unique"] is True
    # Saved fields are engine-private file data: no leak into prompt.
    for field in ("ideal_sha256", "extension_spec", "TASK ", "SEED "):
        assert field not in saved["prompt"]
    summary = ir.summarise_regen({saved["id"]: r})
    assert summary["ideal_checked"] == 1
    assert summary["ideal_identical"] == 1
    assert summary["ideal_not_saved"] == 0
    assert summary["mismatches"] == [] or all(
        m["what"] == "prompt" for m in summary["mismatches"])


def test_extension_tampered_ideal_spec_hash_detected():
    noise, g, saved = _saved_extension_task()
    # Tampered ideal (hash recomputed to match the fake): still
    # flagged against the regenerated ideal.
    fake = g["ideal"] + "X"
    r = ir.regen_extension_task(dict(
        saved, ideal=fake, ideal_sha256=ir.sha256_text(fake)))
    assert r["ideal_identical"] is False
    # Tampered hash only, tampered prompt hash, wrong equivalence.
    r = ir.regen_extension_task(dict(
        saved, ideal_sha256=ir.sha256_text("tampered")))
    assert r["ideal_sha256_identical"] is False
    r = ir.regen_extension_task(dict(
        saved, prompt_sha256=ir.sha256_text("tampered")))
    assert r["prompt_sha256_identical"] is False
    r = ir.regen_extension_task(dict(saved, equivalence="anything"))
    assert r["equivalence_identical"] is False
    summary = ir.summarise_regen({saved["id"]: r})
    assert {"id": saved["id"], "what": "equivalence"} \
        in summary["mismatches"]
    # Inconsistent spec / malformed ideal fail closed.
    for bad in (dict(saved, extension_spec={
                    "extension": noise["extension"],
                    "seed": noise["seed"] + 1,
                    "params": noise["params"]}),
                dict(saved, extension_spec={"extension": "x"}),
                dict(saved, ideal=""),
                dict(saved, ideal=123)):
        r = ir.regen_extension_task(bad)
        assert r["status"] == "refused-by-current-gate", r


def test_extension_missing_fields_labelled_not_passed():
    noise, g, saved = _saved_extension_task()
    # Historical shape: no ideal saved -> labelled, never checked.
    r = ir.regen_extension_task(noise)
    assert r["status"] == "regenerated"
    assert r["ideal_saved"] is False and "ideal_identical" not in r
    summary = ir.summarise_regen({noise["id"]: r})
    assert summary["ideal_checked"] == 0
    assert summary["ideal_not_saved"] == 1
    # Hash-only saving still gives an identity check.
    r = ir.regen_extension_task(dict(
        noise, ideal_sha256=ir.sha256_text(g["ideal"])))
    assert r["ideal_saved"] == "hash-only"
    assert r["ideal_identical"] is True
    # Missing/malformed spec fields: non-regenerable, not guessed.
    for key in ("extension", "seed", "params", "prompt"):
        bad = {k: v for k, v in saved.items() if k != key}
        r = ir.regen_extension_task(bad)
        assert r["status"] == "non-regenerable-from-task-file", key
    r = ir.regen_extension_task(dict(saved, seed=True))
    assert r["status"] == "non-regenerable-from-task-file"


def test_read_canonical_saved_and_verified():
    tasks = ir.load_json("sol-all-branches-tasks-wave1-20261220.json")
    read = next(t for t in tasks if t.get("branch") == "read")
    # Historical READ: canonical not saved -> labelled.
    r = ir.regen_read_task(read)
    assert r["status"] == "regenerated"
    assert r["ideal_saved"] is False
    assert r["prompt_identical"] is True
    assert r["prompt_sha256_identical"] is True
    # As the new writer saves it: canonical + hash + read_spec.
    import sys
    sys.path.insert(0, ir.ROOT)
    from engine.drawing import generate_propagation_task
    from engine.description import canonical_description
    t = generate_propagation_task(seed=read["seed"], width=read["size"],
                                  height=read["size"],
                                  family=read["family"])
    canon = canonical_description(t.ideal)
    saved = dict(read, canonical_description=canon,
                 canonical_description_sha256=ir.sha256_text(canon),
                 read_spec={"family": read["family"],
                            "size": read["size"], "seed": read["seed"]})
    r = ir.regen_read_task(saved)
    assert r["ideal_saved"] is True
    assert r["canonical_description_identical"] is True
    assert r["canonical_description_sha256_identical"] is True
    for field in ("canonical_description", "TASK ", "SEED "):
        assert field not in saved["prompt"]
    # Tampered canonical / inconsistent read_spec detected.
    r = ir.regen_read_task(dict(saved, canonical_description=canon + "X"))
    assert r["canonical_description_identical"] is False
    r = ir.regen_read_task(dict(saved, read_spec={
        "family": read["family"], "size": read["size"],
        "seed": read["seed"] + 1}))
    assert r["status"] == "refused-by-current-gate"
    bad = {k: v for k, v in saved.items() if k != "family"}
    assert ir.regen_read_task(bad)["status"] == \
        "non-regenerable-from-task-file"


if __name__ == "__main__":
    for _name, _fn in sorted(dict(globals()).items()):
        if _name.startswith("test_"):
            _fn()
            print("ok", _name)
    print("all tests passed")
