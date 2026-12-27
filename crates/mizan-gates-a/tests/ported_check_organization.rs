//! Port of tools/test_check_organization.py (17 tests).
//! The Rust checker is bin-only, so these are black-box CLI tests:
//! a temp root with lean/*.lean, MIZAN_GATE_ROOT pointing at it, and
//! the printed counts parsed back. Python keys map as:
//! extra_copies = statement_extra, groups, aliases,
//! full_reproof_groups, proof_extra (all printed by the bin).
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(0);

#[derive(Debug, PartialEq)]
struct Counts {
    groups: i64,
    extra_copies: i64,
    proof_extra: i64,
    aliases: i64,
    full_reproof_groups: i64,
}

fn counts_for(files: &[(&str, &str)]) -> Counts {
    let n = SEQ.fetch_add(1, Ordering::SeqCst);
    let root: PathBuf =
        std::env::temp_dir().join(format!("mizan-org-test-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("lean")).unwrap();
    std::fs::create_dir_all(root.join("crates")).unwrap();
    for (name, src) in files {
        std::fs::write(root.join("lean").join(name), src).unwrap();
    }
    let out = Command::new(env!("CARGO_BIN_EXE_check_organization"))
        .env("MIZAN_GATE_ROOT", &root)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let _ = std::fs::remove_dir_all(&root);
    assert!(
        out.status.success(),
        "stdout={stdout} stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let num_after = |prefix: &str| -> i64 {
        stdout
            .lines()
            .find(|l| l.starts_with(prefix))
            .unwrap_or_else(|| panic!("missing {prefix:?} in {stdout}"))
            .trim_start_matches(prefix)
            .split_whitespace()
            .next()
            .unwrap()
            .parse()
            .unwrap()
    };
    Counts {
        groups: num_after("exact duplicate statement groups: "),
        extra_copies: num_after("statement extra copies (restated semantic names): "),
        proof_extra: num_after("proof extra copies (extra full proofs, debt): "),
        aliases: num_after("duplicate declarations that are short aliases: "),
        full_reproof_groups: num_after("groups with >=2 full re-proofs: "),
    }
}

#[test]
fn same_statement_same_namespace_still_duplicate() {
    let src = "namespace Alpha\ndef foo : Nat := 1\ntheorem t : foo = foo := by rfl\nend Alpha\n";
    let c = counts_for(&[("A.lean", src), ("B.lean", src)]);
    assert_eq!(c.extra_copies, 1);
    assert_eq!(c.full_reproof_groups, 1);
}

#[test]
fn same_text_different_namespace_definitions_not_duplicate() {
    let a = "namespace Alpha\ndef foo : Nat := 1\ntheorem t : foo = foo := by rfl\nend Alpha\n";
    let b = "namespace Beta\ndef foo : Nat := 1\ntheorem t : foo = foo := by rfl\nend Beta\n";
    let c = counts_for(&[("A.lean", a), ("B.lean", b)]);
    assert_eq!(c.extra_copies, 0);
    assert_eq!(c.groups, 0);
}

#[test]
fn root_definition_same_name_still_duplicate() {
    let src = "def foo : Nat := 1\ntheorem t : foo = foo := by rfl\n";
    assert_eq!(
        counts_for(&[("A.lean", src), ("B.lean", src)]).extra_copies,
        1
    );
}

#[test]
fn nested_namespaces() {
    let a = "namespace A\nnamespace B\ndef foo : Nat := 1\ntheorem t : foo = foo := by rfl\nend B\nend A\n";
    let b = "namespace A\nnamespace C\ndef foo : Nat := 1\ntheorem t : foo = foo := by rfl\nend C\nend A\n";
    assert_eq!(counts_for(&[("A.lean", a), ("B.lean", b)]).extra_copies, 0);
    let c_src = "namespace A\nnamespace B\ndef foo : Nat := 1\nend B\ntheorem t : B.foo = B.foo := by rfl\nend A\n";
    let d_src = "namespace A.B\ndef foo : Nat := 1\ntheorem t : foo = foo := by rfl\nend A.B\n";
    assert_eq!(
        counts_for(&[("A.lean", c_src), ("B.lean", d_src)]).extra_copies,
        1
    );
}

#[test]
fn renamed_definition_duplicate_not_detected() {
    // Documented limit, as in the Python test.
    let a = "namespace Alpha\ndef foo : Nat := 1\ntheorem t : foo = 1 := by rfl\nend Alpha\n";
    let b = "namespace Alpha\ndef bar : Nat := 1\ntheorem t : bar = 1 := by rfl\nend Alpha\n";
    assert_eq!(counts_for(&[("A.lean", a), ("B.lean", b)]).extra_copies, 0);
}

#[test]
fn bound_variable_and_string_literal_not_rewritten() {
    let a = "namespace Alpha\ndef score : Nat := 1\ntheorem t : \u{2200} score : Nat, score = score := by intro s; rfl\nend Alpha\n";
    let b = "namespace Beta\ntheorem t : \u{2200} score : Nat, score = score := by intro s; rfl\nend Beta\n";
    assert_eq!(counts_for(&[("A.lean", a), ("B.lean", b)]).extra_copies, 1);
    let a2 =
        "namespace Alpha\ndef foo : Nat := 1\ntheorem t : \"foo\" = \"foo\" := by rfl\nend Alpha\n";
    let b2 = "namespace Beta\ntheorem t : \"foo\" = \"foo\" := by rfl\nend Beta\n";
    assert_eq!(
        counts_for(&[("A.lean", a2), ("B.lean", b2)]).extra_copies,
        1
    );
}

#[test]
fn named_argument_not_rewritten() {
    let a = "namespace Alpha\ndef foo : Nat := 1\ntheorem t : f (foo := 1) = f (foo := 1) := by rfl\nend Alpha\n";
    let b = "namespace Beta\ntheorem t : f (foo := 1) = f (foo := 1) := by rfl\nend Beta\n";
    assert_eq!(counts_for(&[("A.lean", a), ("B.lean", b)]).extra_copies, 1);
}

#[test]
fn constructor_identity_is_namespace_qualified() {
    let a = "namespace Alpha\ninductive Color | red | blue\ntheorem t : red \u{2260} blue := by decide\nend Alpha\n";
    let b = "namespace Beta\ninductive Color | red | blue\ntheorem t : red \u{2260} blue := by decide\nend Beta\n";
    assert_eq!(counts_for(&[("A.lean", a), ("B.lean", b)]).extra_copies, 0);
    assert_eq!(counts_for(&[("A.lean", a), ("B.lean", a)]).extra_copies, 1);
}

#[test]
fn open_and_section_resolution() {
    let a = "namespace Alpha\ndef foo : Nat := 1\nend Alpha\nopen Alpha\ntheorem t : foo = foo := by rfl\n";
    let b = "namespace Alpha\ndef foo : Nat := 1\ntheorem t : foo = foo := by rfl\nend Alpha\n";
    assert_eq!(counts_for(&[("A.lean", a), ("B.lean", b)]).extra_copies, 1);
    let c_src = "namespace Alpha\nsection S\ndef foo : Nat := 1\ntheorem t : foo = foo := by rfl\nend S\nend Alpha\n";
    assert_eq!(
        counts_for(&[("A.lean", c_src), ("B.lean", b)]).extra_copies,
        1
    );
}

#[test]
fn definition_declared_after_theorem_not_used() {
    let a = "namespace Alpha\ntheorem t : foo = foo := by rfl\ndef foo : Nat := 1\nend Alpha\n";
    let b = "namespace Beta\ntheorem t : foo = foo := by rfl\nend Beta\n";
    assert_eq!(counts_for(&[("A.lean", a), ("B.lean", b)]).extra_copies, 1);
}

#[test]
fn alias_classification_unchanged() {
    let src = "namespace Alpha\ndef foo : Nat := 1\ntheorem t : foo = foo := rfl\nend Alpha\n";
    let c = counts_for(&[("A.lean", src), ("B.lean", src)]);
    assert_eq!(c.extra_copies, 1);
    assert_eq!(c.aliases, 2);
    assert_eq!(c.full_reproof_groups, 0);
}

#[test]
fn pattern_matching_proof_arms_not_in_statement() {
    let a = "theorem t : \u{2200} l : List Nat, l.length = l.length\n  | [] => rfl\n  | _ :: l => rfl\n";
    let b = "theorem u : \u{2200} l : List Nat, l.length = l.length := fun l => rfl\n";
    let c = counts_for(&[("A.lean", a), ("B.lean", b)]);
    assert_eq!(c.extra_copies, 1);
    assert_eq!(c.aliases, 1);
    assert_eq!(c.full_reproof_groups, 0);
}

#[test]
fn match_expression_in_statement_not_truncated() {
    let a = "theorem t : (fun x => match x with | 0 => 1 | _ => 2) 0 = 1 := rfl\n";
    let b = "theorem u : (fun x => match x with | 0 => 1 | _ => 3) 0 = 1 := rfl\n";
    assert_eq!(counts_for(&[("A.lean", a), ("B.lean", b)]).extra_copies, 0);
    assert_eq!(counts_for(&[("A.lean", a), ("B.lean", a)]).extra_copies, 1);
    let c_src = "theorem t : (match 0 with\n  | 0 => 1\n  | _ => 2) = 1 := rfl\n";
    let d_src = "theorem u : (match 0 with\n  | 0 => 1\n  | _ => 3) = 1 := rfl\n";
    assert_eq!(
        counts_for(&[("A.lean", c_src), ("B.lean", d_src)]).extra_copies,
        0
    );
}

#[test]
fn short_pattern_proof_is_full_not_alias() {
    let src = "theorem t : \u{2200} l : List Nat, l.length = l.length\n  | [] => rfl\n  | _ :: l => rfl\n";
    let c = counts_for(&[("A.lean", src), ("B.lean", src)]);
    assert_eq!(c.extra_copies, 1);
    assert_eq!(c.aliases, 0);
    assert_eq!(c.full_reproof_groups, 1);
}

#[test]
fn private_protected_lemma_and_attribute_visibility() {
    let plain = "theorem u : 1 = 1 := rfl\n";
    for src in [
        "private theorem t : 1 = 1 := rfl\n",
        "protected theorem t : 1 = 1 := rfl\n",
        "lemma t : 1 = 1 := rfl\n",
        "private lemma t : 1 = 1 := rfl\n",
        "@[simp] theorem t : 1 = 1 := rfl\n",
        "@[simp, norm_cast] private theorem t : 1 = 1 := rfl\n",
    ] {
        assert_eq!(
            counts_for(&[("A.lean", src), ("B.lean", plain)]).extra_copies,
            1,
            "{src}"
        );
    }
    let a = "namespace A\nprivate def foo : Nat := 1\ntheorem t : foo = foo := rfl\nend A\n";
    let b = "namespace B\nprivate def foo : Nat := 1\ntheorem t : foo = foo := rfl\nend B\n";
    assert_eq!(counts_for(&[("A.lean", a), ("B.lean", b)]).extra_copies, 0);
}

#[test]
fn comment_markers_inside_literals_are_text() {
    let a = "theorem t : \"--x\" = \"--x\" := rfl\n";
    let b = "theorem u : \"--y\" = \"--y\" := rfl\n";
    assert_eq!(counts_for(&[("A.lean", a), ("B.lean", b)]).extra_copies, 0);
    assert_eq!(counts_for(&[("A.lean", a), ("B.lean", a)]).extra_copies, 1);
    let c = "theorem t : \"/-x\" = \"/-x\" := rfl\n";
    let d = "theorem u : \"/-y\" = \"/-y\" := rfl\n";
    assert_eq!(counts_for(&[("A.lean", c), ("B.lean", d)]).extra_copies, 0);
    let e = "theorem t : r#\"--x\"# = r#\"--x\"# := rfl\n";
    let f = "theorem u : r#\"--y\"# = r#\"--y\"# := rfl\n";
    assert_eq!(counts_for(&[("A.lean", e), ("B.lean", f)]).extra_copies, 0);
    let g = "theorem t : '(' = '(' := rfl\n";
    let h = "theorem u : '(' = '(' := by rfl\n";
    assert_eq!(counts_for(&[("A.lean", g), ("B.lean", h)]).extra_copies, 1);
}

#[test]
fn split_statement_vs_proof_extra() {
    let full = "theorem t : 1 = 1 := by rfl\n";
    let c = counts_for(&[
        ("A.lean", full),
        ("B.lean", "theorem u : 1 = 1 := by rfl\n"),
    ]);
    assert_eq!(c.extra_copies, 1);
    assert_eq!(c.proof_extra, 1);
    let alias = "theorem u : 1 = 1 := t\n";
    let c = counts_for(&[("A.lean", full), ("B.lean", alias)]);
    assert_eq!(c.extra_copies, 1);
    assert_eq!(c.proof_extra, 0);
    assert_eq!(c.aliases, 1);
    let c = counts_for(&[
        ("A.lean", full),
        ("B.lean", alias),
        ("C.lean", "theorem v : 1 = 1 := t\n"),
    ]);
    assert_eq!(c.extra_copies, 2);
    assert_eq!(c.proof_extra, 0);
    assert_eq!(c.aliases, 2);
    let c = counts_for(&[("A.lean", alias), ("B.lean", "theorem v : 1 = 1 := t\n")]);
    assert_eq!(c.extra_copies, 1);
    assert_eq!(c.proof_extra, 0);
    assert_eq!(c.aliases, 2);
}
