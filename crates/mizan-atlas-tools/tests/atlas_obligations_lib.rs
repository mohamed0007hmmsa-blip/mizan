//! Behavioral obligations rung 2 (lock v2, 2026-12-28), src_lib
//! surface segment only: kept in its own test file so a planted
//! fault dropping a module from the public surface fails these
//! tests at runtime instead of breaking compilation of the whole
//! rung-2 obligation file. Registered in
//! `crates/mizan-gates-a/atlas-obligations.json`.

use mizan_atlas_tools::json::{parse, Value};

fn pj(text: &str) -> Value {
    parse(text).unwrap_or(Value::Null)
}

#[test]
fn obl2_lib_surface_graph_modes_write_callable() {
    let lib = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/lib.rs"),
    )
    .unwrap();
    assert!(lib.contains("pub mod atlas_modes;"), "modes surface");
    assert!(lib.contains("pub mod atlas_graph;"), "graph surface");
    assert_eq!(mizan_atlas_tools::atlas_graph::ATLAS_SCHEMA_VERSION, 9);
    assert_eq!(
        mizan_atlas_tools::atlas_write::py_str(&Value::Bool(false)),
        "False"
    );
    assert_eq!(mizan_atlas_tools::atlas_gate::ALLOWED_AXIOMS.len(), 3);
    assert_eq!(
        mizan_atlas_tools::atlas_modes::DIMENSION_KEYS,
        [
            "D1_structure",
            "D2_declared",
            "D3_semantic",
            "D4_proof",
            "D5_duplication",
            "D6_impact",
        ]
    );
}

#[test]
fn obl2_lib_surface_premise_impact_items_callable() {
    let lib = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/lib.rs"),
    )
    .unwrap();
    assert!(lib.contains("pub mod atlas_premise;"), "premise surface");
    assert!(lib.contains("pub mod atlas_impact;"), "impact surface");
    let summary = mizan_atlas_tools::atlas_premise::check_registry_summary(
        &pj(r#"{"schema_version":99,"leaves":[]}"#),
        std::path::Path::new("."),
    );
    assert_eq!(summary.get("premise_leaves"), Some(&Value::Int(0)));
    assert!(
        mizan_atlas_tools::atlas_impact::impact_index(&pj(r#"{"nodes":[],"edges":[]}"#), None)
            .is_ok()
    );
}

// ---- 19 src_py ----

#[test]
fn obl2_lib_surface_atlas_items_public() {
    // R18a repair: atlas_items must stay on the public lib surface
    // (its items are pub(crate), so the surface declaration itself
    // is the observable); dropping it to pub(crate) fails here at
    // runtime while the package still compiles.
    let lib = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/lib.rs"),
    )
    .unwrap();
    assert!(lib.contains("pub mod atlas_items;"), "atlas_items surface");
    assert!(
        !lib.contains("pub(crate) mod atlas_items;"),
        "atlas_items surface"
    );
}

// ---- rung10 expansion: segment 30 tests_atlas_obligations_lib
// surface cases, registered obl-30a..obl-30d in
// atlas-obligations.json. Faults drop a module from the public
// lib surface; the text assertion flips at runtime.

fn obl10_lib_text() -> String {
    std::fs::read_to_string(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/lib.rs"))
        .unwrap()
}

#[test]
fn obl10_lib_surface_general_gate_public() {
    let lib = obl10_lib_text();
    assert!(
        lib.contains("pub mod atlas_general_gate;"),
        "general gate surface"
    );
    assert_eq!(mizan_atlas_tools::atlas_general_gate::PATTERN_VERSION, 21);
    let src = format!("#[{}]\nfn t() {{ assert!(true); }}\n", "test");
    assert_eq!(
        mizan_atlas_tools::atlas_general_gate::count_tests_in_source("lib.rs", &src),
        1
    );
}

#[test]
fn obl10_lib_surface_contract_gate_public() {
    let lib = obl10_lib_text();
    assert!(lib.contains("pub mod atlas_contract;"), "contract surface");
    assert!(lib.contains("pub mod atlas_gate;"), "gate surface");
    assert_eq!(
        mizan_atlas_tools::atlas_gate::sorry_atoms("theorem t := by sorry\n"),
        vec!["sorry".to_string()]
    );
}

#[test]
fn obl10_lib_surface_toml_parsers_public() {
    let lib = obl10_lib_text();
    assert!(lib.contains("pub mod atlas_toml;"), "atlas_toml surface");
    assert!(lib.contains("pub mod toml;"), "toml surface");
    assert!(mizan_atlas_tools::atlas_toml::parse("a = 1\n").is_ok());
    assert!(mizan_atlas_tools::toml::parse("a = 1\n").is_ok());
}

#[test]
fn obl10_lib_surface_foundation_public() {
    let lib = obl10_lib_text();
    for module in ["hash", "globmatch", "json", "py", "argparse"] {
        assert!(
            lib.contains(&format!("pub mod {module};")),
            "{module} surface"
        );
    }
    assert_eq!(mizan_atlas_tools::py::lower("ABC"), "abc");
    assert!(mizan_atlas_tools::globmatch::fnmatch("a.rs", "*.rs"));
    assert_eq!(mizan_atlas_tools::argparse::parse_py_int("42"), Some(42));
}
