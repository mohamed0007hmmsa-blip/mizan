#!/usr/bin/env python3
"""Tests for check_organization namespace-aware statement identity.
Run: python3 -m pytest tools/test_check_organization.py -q
(or plain python3 tools/test_check_organization.py)"""
import os
import pathlib
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_organization import duplicate_counts, lean_decls


def counts_for(files):
    """files: {filename: lean source} -> duplicate_counts over all of them."""
    with tempfile.TemporaryDirectory() as tmp:
        lean = pathlib.Path(tmp) / "lean"
        lean.mkdir()
        for name, source in files.items():
            (lean / name).write_text(source)
        return duplicate_counts(lean_decls(pathlib.Path(tmp)))


def test_same_statement_same_namespace_still_duplicate():
    src = "namespace Alpha\ndef foo : Nat := 1\ntheorem t : foo = foo := by rfl\nend Alpha\n"
    c = counts_for({"A.lean": src, "B.lean": src})
    assert c["extra_copies"] == 1 and c["full_reproof_groups"] == 1


def test_same_text_different_namespace_definitions_not_duplicate():
    a = "namespace Alpha\ndef foo : Nat := 1\ntheorem t : foo = foo := by rfl\nend Alpha\n"
    b = "namespace Beta\ndef foo : Nat := 1\ntheorem t : foo = foo := by rfl\nend Beta\n"
    c = counts_for({"A.lean": a, "B.lean": b})
    assert c["extra_copies"] == 0 and c["groups"] == 0


def test_root_definition_same_name_still_duplicate():
    src = "def foo : Nat := 1\ntheorem t : foo = foo := by rfl\n"
    c = counts_for({"A.lean": src, "B.lean": src})
    assert c["extra_copies"] == 1


def test_nested_namespaces():
    # A.B.foo and A.C.foo are distinct definitions: no collision.
    a = ("namespace A\nnamespace B\ndef foo : Nat := 1\n"
         "theorem t : foo = foo := by rfl\nend B\nend A\n")
    b = ("namespace A\nnamespace C\ndef foo : Nat := 1\n"
         "theorem t : foo = foo := by rfl\nend C\nend A\n")
    assert counts_for({"A.lean": a, "B.lean": b})["extra_copies"] == 0
    # Partial qualification normalizes: B.foo inside A is A.B.foo, the same
    # definition as foo inside A.B (also written with a dotted namespace).
    c_src = ("namespace A\nnamespace B\ndef foo : Nat := 1\nend B\n"
             "theorem t : B.foo = B.foo := by rfl\nend A\n")
    d_src = ("namespace A.B\ndef foo : Nat := 1\n"
             "theorem t : foo = foo := by rfl\nend A.B\n")
    assert counts_for({"A.lean": c_src, "B.lean": d_src})["extra_copies"] == 1


def test_renamed_definition_duplicate_not_detected():
    # Documented limit: same body under a different definition name is a
    # true organizational duplicate this checker does NOT catch.  Catching
    # it by body fingerprint would re-merge namespace-distinct definitions
    # with identical bodies, which namespace qualification exists to split.
    a = "namespace Alpha\ndef foo : Nat := 1\ntheorem t : foo = 1 := by rfl\nend Alpha\n"
    b = "namespace Alpha\ndef bar : Nat := 1\ntheorem t : bar = 1 := by rfl\nend Alpha\n"
    assert counts_for({"A.lean": a, "B.lean": b})["extra_copies"] == 0


def test_bound_variable_and_string_literal_not_rewritten():
    # `score` is bound by the ∀ binder in both files; only Alpha also has a
    # definition of that name.  Rewriting the binder would falsely split.
    a = ("namespace Alpha\ndef score : Nat := 1\n"
         "theorem t : ∀ score : Nat, score = score := by intro s; rfl\nend Alpha\n")
    b = ("namespace Beta\n"
         "theorem t : ∀ score : Nat, score = score := by intro s; rfl\nend Beta\n")
    assert counts_for({"A.lean": a, "B.lean": b})["extra_copies"] == 1
    # Identifiers inside string literals are text, not references.
    a2 = 'namespace Alpha\ndef foo : Nat := 1\ntheorem t : "foo" = "foo" := by rfl\nend Alpha\n'
    b2 = 'namespace Beta\ntheorem t : "foo" = "foo" := by rfl\nend Beta\n'
    assert counts_for({"A.lean": a2, "B.lean": b2})["extra_copies"] == 1


def test_named_argument_not_rewritten():
    a = ("namespace Alpha\ndef foo : Nat := 1\n"
         "theorem t : f (foo := 1) = f (foo := 1) := by rfl\nend Alpha\n")
    b = ("namespace Beta\n"
         "theorem t : f (foo := 1) = f (foo := 1) := by rfl\nend Beta\n")
    assert counts_for({"A.lean": a, "B.lean": b})["extra_copies"] == 1


def test_constructor_identity_is_namespace_qualified():
    a = ("namespace Alpha\ninductive Color | red | blue\n"
         "theorem t : red ≠ blue := by decide\nend Alpha\n")
    b = ("namespace Beta\ninductive Color | red | blue\n"
         "theorem t : red ≠ blue := by decide\nend Beta\n")
    assert counts_for({"A.lean": a, "B.lean": b})["extra_copies"] == 0
    assert counts_for({"A.lean": a, "B.lean": a})["extra_copies"] == 1


def test_open_and_section_resolution():
    # After `end Alpha`, `open Alpha` makes foo resolve to Alpha.foo again.
    a = ("namespace Alpha\ndef foo : Nat := 1\nend Alpha\nopen Alpha\n"
         "theorem t : foo = foo := by rfl\n")
    b = ("namespace Alpha\ndef foo : Nat := 1\n"
         "theorem t : foo = foo := by rfl\nend Alpha\n")
    assert counts_for({"A.lean": a, "B.lean": b})["extra_copies"] == 1
    # A section is not a namespace: it must not enter the qualified name.
    c_src = ("namespace Alpha\nsection S\ndef foo : Nat := 1\n"
             "theorem t : foo = foo := by rfl\nend S\nend Alpha\n")
    assert counts_for({"A.lean": c_src, "B.lean": b})["extra_copies"] == 1


def test_definition_declared_after_theorem_not_used():
    # Only definitions declared before the theorem can be its references;
    # a later same-name definition must not split the statement.
    a = ("namespace Alpha\ntheorem t : foo = foo := by rfl\n"
         "def foo : Nat := 1\nend Alpha\n")
    b = "namespace Beta\ntheorem t : foo = foo := by rfl\nend Beta\n"
    assert counts_for({"A.lean": a, "B.lean": b})["extra_copies"] == 1


def test_alias_classification_unchanged():
    # Short non-`by` proofs are aliases, reported apart from full re-proofs.
    src = "namespace Alpha\ndef foo : Nat := 1\ntheorem t : foo = foo := rfl\nend Alpha\n"
    c = counts_for({"A.lean": src, "B.lean": src})
    assert c["extra_copies"] == 1 and c["aliases"] == 2
    assert c["full_reproof_groups"] == 0


if __name__ == "__main__":
    for name, fn in sorted(dict(globals()).items()):
        if name.startswith("test_"):
            fn()
            print("ok", name)
    print("all tests passed")
