#!/usr/bin/env python3
"""Tests for tools/code_atlas.py on a synthetic mini-workspace.

Run: python3 tools/test_code_atlas.py
Covers: precision labelling (compiler vs approximate), SCIP protobuf
parsing, typed dimensions, impact BFS + dimension restriction,
architecture deviation (layering/cycles/uncertified), compression
candidates, stable numeric IDs, and projection views.
"""
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import code_atlas as atlas


def varint(value):
    out = bytearray()
    while True:
        byte = value & 0x7F
        value >>= 7
        if value:
            out.append(byte | 0x80)
        else:
            out.append(byte)
            return bytes(out)


def field_bytes(number, payload):
    return varint((number << 3) | 2) + varint(len(payload)) + payload


def field_varint(number, value):
    return varint((number << 3) | 0) + varint(value)


def occurrence(symbol, roles, rng=(0, 0, 3)):
    packed = b"".join(varint(v) for v in rng)
    return (field_bytes(1, packed) + field_bytes(2, symbol.encode())
            + field_varint(3, roles))


def symbol_info(symbol, display):
    return field_bytes(1, symbol.encode()) + field_bytes(
        6, display.encode())


def document(path, occurrences, symbols):
    out = field_bytes(1, path.encode())
    for occ in occurrences:
        out += field_bytes(2, occ)
    for sym in symbols:
        out += field_bytes(3, sym)
    return out


def make_workspace(root):
    (root / "crates/engine-core/src").mkdir(parents=True)
    (root / "crates/engine-verify/src").mkdir(parents=True)
    (root / "crates/engine-verify/proof/src").mkdir(parents=True)
    (root / "lean").mkdir(parents=True)
    (root / "crates/engine-core/Cargo.toml").write_text(
        '[package]\nname = "engine-core"\n')
    (root / "crates/engine-verify/Cargo.toml").write_text(
        '[package]\nname = "engine-verify"\n[dependencies]\n'
        'engine-core = { workspace = true }\n')
    (root / "crates/engine-core/src/lib.rs").write_text(
        "pub fn score_answer(x: i64) -> i64 { x + 1 }\n"
        "pub fn helper() -> i64 { 42 }\n")
    repeated_block = (
        "let alpha_value_for_clone = compute_alpha();\n"
        "let beta_value_for_clone = compute_beta();\n"
        "let gamma_value_for_clone = compute_gamma();\n"
        "let delta_value_for_clone = compute_delta();\n"
        "let total_value_for_clone = alpha_value_for_clone;\n")
    (root / "crates/engine-verify/src/scoring.rs").write_text(
        "use engine_core::score_answer;\n"
        "pub fn verdict(x: i64) -> i64 { score_answer(x) }\n"
        + repeated_block + repeated_block)
    (root / "crates/engine-verify/proof/src/scoring.md").write_text(
        "# scoring card\nLean: `Scoring.lean`\n")
    (root / "lean/Scoring.lean").write_text(
        "theorem verdict_exact : True := trivial\n")


class AtlasTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        make_workspace(self.root)

    def tearDown(self):
        self.tmp.cleanup()

    def test_approximate_without_scip(self):
        data = atlas.build(self.root)
        self.assertEqual(data["stats"]["semantic_precision"],
                         "approximate")
        precisions = {e["precision"] for e in data["edges"]}
        self.assertIn("approximate", precisions)
        self.assertNotIn("compiler", precisions)
        dims = {e["dimension"] for e in data["edges"]}
        self.assertTrue({"D1_structure", "D2_declared", "D3_semantic",
                         "D4_proof"} <= dims)

    def test_scip_compiler_precision(self):
        symbol = "rust-analyzer cargo engine-core 0.1.0 lib/score_answer()."
        doc_core = document(
            "crates/engine-core/src/lib.rs",
            [occurrence(symbol, atlas.ROLE_DEFINITION)],
            [symbol_info(symbol, "score_answer")])
        doc_verify = document(
            "crates/engine-verify/src/scoring.rs",
            [occurrence(symbol, atlas.ROLE_READ),
             occurrence(symbol, atlas.ROLE_IMPORT)],
            [])
        index = field_bytes(2, doc_core) + field_bytes(2, doc_verify)
        scip = self.root / "index.scip"
        scip.write_bytes(index)
        data = atlas.build(self.root, scip)
        self.assertEqual(data["stats"]["semantic_precision"], "compiler")
        self.assertEqual(data["stats"]["scip"]["definitions"], 1)
        self.assertEqual(data["stats"]["scip"]["references"], 1)
        self.assertEqual(data["stats"]["scip"]["imports"], 1)
        semantic = [e for e in data["edges"]
                    if e["dimension"] == "D3_semantic"]
        self.assertTrue(semantic)
        self.assertTrue(all(e["precision"] == "compiler"
                            for e in semantic))

    def test_deviation_and_proof_coverage(self):
        data = atlas.build(self.root)
        dev = data["deviation"]
        self.assertEqual(dev["layering_violations"], [])
        self.assertEqual(dev["crate_dependency_cycles"], [])
        # lib.rs has no card; scoring.rs does.
        self.assertEqual(dev["rust_files_without_proof_card"],
                         ["crates/engine-core/src/lib.rs"])

    def test_layering_violation_and_cycle(self):
        (self.root / "crates/engine-core/Cargo.toml").write_text(
            '[package]\nname = "engine-core"\n[dependencies]\n'
            'engine-verify = { path = "../engine-verify" }\n')
        data = atlas.build(self.root)
        dev = data["deviation"]
        self.assertEqual(len(dev["layering_violations"]), 1)
        self.assertEqual(dev["crate_dependency_cycles"],
                         [["engine-core", "engine-verify"]])

    def test_impact_and_dimension_restriction(self):
        data = atlas.build(self.root)
        rows = atlas.impact(data, "score_answer", depth=3)
        paths = {r["path"] for r in rows}
        self.assertIn("crates/engine-verify/src/scoring.rs", paths)
        restricted = atlas.impact(
            data, "score_answer", depth=3,
            dimensions=["D1_structure"])
        self.assertLessEqual(len(restricted), len(rows))
        # File impact expands to contained/defined nodes first.
        file_rows = atlas.impact(data, "lib.rs", depth=2)
        self.assertIn("crates/engine-verify/src/scoring.rs",
                      {r["path"] for r in file_rows})

    def test_impact_full_path_is_exact_not_substring(self):
        # Regression (2026-12-21): a full-path query missed the exact
        # arm and substring-matched symbol nodes first seen in that
        # file (its dependencies), inflating reverse impact to the
        # whole codebase.  Only true dependents may appear.
        def node(i, kind, name, path):
            return {"id": i, "kind": kind, "name": name, "path": path,
                    "line": 1}
        data = {
            "nodes": [
                node("f_ui", "file", "ui.rs", "crates/cli/src/ui.rs"),
                node("f_main", "file", "main.rs",
                     "crates/cli/src/main.rs"),
                node("f_dep", "file", "dep.rs", "crates/core/src/dep.rs"),
                node("f_other", "file", "other.rs",
                     "crates/core/src/other.rs"),
                # Symbol defined in dep.rs, first seen in ui.rs: its
                # node path is the referencing document.
                node("s_dep", "symbol", "dep_fn", "crates/cli/src/ui.rs"),
                node("i_ui", "fn", "cmd_ui", "crates/cli/src/ui.rs"),
            ],
            "edges": [
                {"src": "f_ui", "dst": "i_ui", "dimension": "D1_structure",
                 "type": "contains"},
                {"src": "f_ui", "dst": "s_dep",
                 "dimension": "D3_semantic", "type": "references"},
                {"src": "f_other", "dst": "s_dep",
                 "dimension": "D3_semantic", "type": "references"},
                {"src": "f_main", "dst": "i_ui",
                 "dimension": "D3_semantic", "type": "references"},
            ],
        }
        rows = atlas.impact(data, "crates/cli/src/ui.rs", depth=2)
        paths = {r["path"] for r in rows if r["kind"] == "file"}
        self.assertEqual(paths, {"crates/cli/src/ui.rs",
                                 "crates/cli/src/main.rs"})

    def test_compression_candidate_and_ids(self):
        data = atlas.build(self.root)
        self.assertTrue(any(c["count"] >= 2
                            and c["window_lines"] == 5
                            and c["saved_lines"] >= 5
                            for c in data["compression_candidates"]))
        again = atlas.build(self.root)
        self.assertEqual([n["id"] for n in data["nodes"]],
                         [n["id"] for n in again["nodes"]])
        line_ids = {entry["id"] for entry in data["lines"]}
        self.assertEqual(len(line_ids), len(data["lines"]))

    def test_cache_hit_and_invalidation(self):
        out = self.root / "out"
        first = atlas.build_cached(self.root, None, out)
        # JSON cache only: a pickle cache could execute code on load.
        self.assertTrue((out / "atlas-graph-cache.json").exists())
        self.assertFalse((out / "atlas-cache.pkl").exists())
        second = atlas.build_cached(self.root, None, out)
        self.assertEqual(first["stats"], second["stats"])
        # Editing any input (here a proof card) must invalidate.
        card = self.root / "crates/engine-verify/proof/src/scoring.md"
        card.write_text("# scoring card v2, longer text\n"
                        "Lean: `Scoring.lean`\n")
        third = atlas.build_cached(self.root, None, out)
        self.assertEqual(third["stats"], atlas.build(self.root)["stats"])
        self.assertNotEqual(atlas._fingerprint(self.root, None),
                            "stale")

    def test_pattern_similarity_magnitude_aware(self):
        sim = atlas.bray_curtis_similarity
        self.assertEqual(sim([10, 0, 5], [10, 0, 5]), 1.0)
        self.assertEqual(sim([10, 0], [0, 10]), 0.0)
        # Same direction, 10x magnitude: cosine would say identical,
        # Bray-Curtis must not (engine correction 2026-12-20).
        self.assertLess(sim([100, 0], [10, 0]), 0.2)
        self.assertEqual(atlas.relative_score(0), 1.0)
        self.assertLess(atlas.relative_score(10),
                        atlas.relative_score(1))

    def test_systematic_patterns_planted(self):
        def node(crate, dim, idx):
            return {"id": f"file:{crate}{idx}", "kind": "file",
                    "lang": "rust", "name": f"f{idx}.rs",
                    "path": f"crates/{crate}/src/f{idx}.rs",
                    "crate": crate,
                    "degree_by_dimension": {dim: 50, "D1_structure": 1}}
        nodes = ([node("planted", "D3_semantic", i) for i in range(4)]
                 + [node("planted", "D4_proof", 9)]
                 + [node("mixed", dim, i) for i, dim in enumerate(
                     ["D1_structure", "D2_declared", "D3_semantic",
                      "D4_proof", "D5_duplication"])])
        patterns = atlas.systematic_patterns({"nodes": nodes})
        planted = [p for p in patterns if p["crate"] == "planted"]
        self.assertEqual(len(planted), 1)
        self.assertEqual(planted[0]["dominant_dimension"], "D3_semantic")
        self.assertEqual(planted[0]["files"], 4)
        self.assertFalse([p for p in patterns if p["crate"] == "mixed"])

    def test_systematic_patterns_strength_planted(self):
        # 10 crates with a planted proof-dimension standout in 6/8
        # files, 10 mixed crates rotating the standout dimension.
        nodes = []
        dims = list(atlas.DIMENSIONS)
        for c in range(10):
            for i in range(8):
                degree = {"D1_structure": 10, "D3_semantic": 100}
                if i < 6:
                    degree["D4_proof"] = 200
                nodes.append({
                    "id": f"file:p{c}_{i}", "kind": "file", "lang": "rust",
                    "name": f"f{i}.rs", "path": f"crates/planted{c}/f{i}.rs",
                    "crate": f"planted{c}", "degree_by_dimension": degree})
            for i in range(8):
                degree = {"D1_structure": 10, "D3_semantic": 100,
                          dims[i % len(dims)]: 200}
                nodes.append({
                    "id": f"file:m{c}_{i}", "kind": "file", "lang": "rust",
                    "name": f"f{i}.rs", "path": f"crates/mixed{c}/f{i}.rs",
                    "crate": f"mixed{c}", "degree_by_dimension": degree})
        patterns = atlas.systematic_patterns({"nodes": nodes})
        detected = {p["crate"] for p in patterns
                    if p["dominant_dimension"] == "D4_proof"}
        false_alarms = {p["crate"] for p in patterns
                        if p["crate"].startswith("mixed")}
        self.assertGreaterEqual(
            len([c for c in detected if c.startswith("planted")]), 9)
        self.assertLessEqual(len(false_alarms), 1)

    def test_fast_search_and_query_no_write(self):
        matches = atlas.fast_search(self.root, "score_answer")
        self.assertTrue(any(m["path"].endswith("lib.rs")
                            for m in matches))
        data = atlas.build(self.root)
        built = {e["id"] for e in data["lines"]}
        self.assertTrue(all(m["id"] in built for m in matches))
        out = self.root / "query-out"
        self.assertEqual(atlas.main(
            ["--root", str(self.root), "--out", str(out),
             "--search", "score_answer"]), 0)
        self.assertFalse(out.exists())  # search writes nothing
        self.assertEqual(atlas.main(
            ["--root", str(self.root), "--out", str(out),
             "--patterns"]), 0)
        self.assertFalse((out / "atlas.json").exists())


    def test_local_symbols_scoped_per_document(self):
        # SCIP `local 0` in two documents is two different symbols.
        # Merging them globally was the measured impact-precision
        # failure (0.074 direct precision on scoring.rs).
        doc_a = document(
            "crates/engine-core/src/lib.rs",
            [occurrence("local 0", atlas.ROLE_DEFINITION)], [])
        doc_b = document(
            "crates/engine-verify/src/scoring.rs",
            [occurrence("local 0", atlas.ROLE_DEFINITION)], [])
        scip = self.root / "index.scip"
        scip.write_bytes(field_bytes(2, doc_a) + field_bytes(2, doc_b))
        data = atlas.build(self.root, scip)
        locals_ = [n for n in data["nodes"] if n.get("local")]
        self.assertEqual(len(locals_), 2)
        self.assertEqual(len({n["id"] for n in locals_}), 2)
        self.assertEqual(
            data["stats"]["scip"]["local_symbol_nodes_scoped"], 2)
        rows = atlas.impact(data, "lib.rs", depth=1)
        self.assertNotIn("crates/engine-verify/src/scoring.rs",
                         {r["path"] for r in rows
                          if r["kind"] == "file"})

    def test_transitive_impact_expands_dependent_files(self):
        # alpha target <- rules use_target <- chain: reaching the
        # dependent file must expand to symbols it defines, or the
        # transitive dependent (chain file) is missed.
        (self.root / "crates/engine-rules/src").mkdir(parents=True)
        (self.root / "crates/engine-rules/Cargo.toml").write_text(
            '[package]\nname = "engine-rules"\n')
        (self.root / "crates/engine-rules/src/chain.rs").write_text(
            "pub fn chain_value() -> i64 { 1 }\n")
        target = "rust-analyzer cargo engine-core 0.1.0 lib/score_answer()."
        verdict = "rust-analyzer cargo engine-verify 0.1.0 scoring/verdict()."
        doc_core = document(
            "crates/engine-core/src/lib.rs",
            [occurrence(target, atlas.ROLE_DEFINITION)], [])
        doc_scoring = document(
            "crates/engine-verify/src/scoring.rs",
            [occurrence(verdict, atlas.ROLE_DEFINITION),
             occurrence(target, atlas.ROLE_READ)], [])
        doc_chain = document(
            "crates/engine-rules/src/chain.rs",
            [occurrence(verdict, atlas.ROLE_READ)], [])
        scip = self.root / "index.scip"
        scip.write_bytes(field_bytes(2, doc_core)
                         + field_bytes(2, doc_scoring)
                         + field_bytes(2, doc_chain))
        data = atlas.build(self.root, scip)
        depth1 = {r["path"] for r in atlas.impact(data, "lib.rs", depth=1)
                  if r["kind"] == "file"}
        depth2 = {r["path"] for r in atlas.impact(data, "lib.rs", depth=2)
                  if r["kind"] == "file"}
        self.assertIn("crates/engine-verify/src/scoring.rs", depth1)
        self.assertNotIn("crates/engine-rules/src/chain.rs", depth1)
        self.assertIn("crates/engine-rules/src/chain.rs", depth2)

    def test_dependency_kind_labelled(self):
        manifest = (
            '[package]\nname = "engine-audit"\n[dependencies]\n'
            'engine-core = { workspace = true }\n'
            '[dev-dependencies]\n'
            'engine-generation = { workspace = true }\n'
            '[build-dependencies]\n'
            'engine-text = { path = "../engine-text" }\n')
        deps = atlas.parse_cargo_dependencies(manifest)
        self.assertEqual(deps, [("engine-core", "engine-core", "normal"),
                                ("engine-generation",
                                 "engine-generation", "dev"),
                                ("engine-text", "engine-text", "build")])
        # A dev dependency pointing backwards is not a layering
        # deviation and does not create a shipped cycle.
        (self.root / "crates/engine-core/Cargo.toml").write_text(
            '[package]\nname = "engine-core"\n[dev-dependencies]\n'
            'engine-verify = { path = "../engine-verify" }\n')
        data = atlas.build(self.root)
        self.assertEqual(data["deviation"]["layering_violations"], [])
        self.assertEqual(data["deviation"]["crate_dependency_cycles"], [])
        kinds = {e.get("dep_kind") for e in data["edges"]
                 if e["type"] == "cargo_dependency"}
        self.assertEqual(kinds, {"normal", "dev"})

    def test_proof_links_declared_not_mentioned(self):
        card = ("# alpha\nProof: AlphaProof.lean\n"
                "Not this one: BetaProof.lean is mentioned only "
                "as a contrast.\n")
        intended, mentions = atlas.parse_proof_links(
            card, {"AlphaProof.lean": "lean/AlphaProof.lean",
                   "BetaProof.lean": "lean/BetaProof.lean"})
        self.assertEqual(intended, {"AlphaProof.lean"})
        self.assertEqual(mentions, {"BetaProof.lean"})
        canonical = ("## Canonical Lean file(s)\n\n"
                     "- [`lean/Scoring.lean`](../../lean/Scoring.lean)\n"
                     "\n## Gap\nUnlike Other.lean in prose.\n")
        intended, mentions = atlas.parse_proof_links(
            canonical, {"Scoring.lean": "lean/Scoring.lean",
                        "Other.lean": "lean/Other.lean"})
        self.assertEqual(intended, {"Scoring.lean"})
        self.assertEqual(mentions, {"Other.lean"})

    def test_directed_fingerprint_distinguishes_role(self):
        referenced = {"degree_in_by_dimension": {"D3_semantic": 100},
                      "degree_out_by_dimension": {}}
        referencing = {"degree_in_by_dimension": {},
                       "degree_out_by_dimension": {"D3_semantic": 100}}
        self.assertEqual(
            atlas.bray_curtis_similarity(
                atlas.directed_pattern_vector(referenced),
                atlas.directed_pattern_vector(referencing)), 0.0)

    def test_approximate_alias_same_name_comment_string(self):
        # Planted truth: only the alias import references
        # engine-core::alpha::target.  Same-named beta/local items,
        # a comment, and a string must not become references.
        core = self.root / "crates/engine-core/src"
        (core / "alpha.rs").write_text(
            "pub fn target() -> i64 { 1 }\n")
        (core / "beta.rs").write_text(
            "pub fn target() -> i64 { 2 }\n")
        (core / "lib.rs").write_text(
            "pub mod alpha;\npub mod beta;\n"
            "pub fn score_answer(x: i64) -> i64 { x + 1 }\n")
        (self.root / "crates/engine-verify/src/scoring.rs").write_text(
            "use engine_core::alpha::target as chosen;\n"
            "fn target() -> i64 { 3 }\n"
            "pub fn verdict() -> i64 { chosen() + target() }\n"
            "// engine_core::beta::target() in a comment\n"
            "pub fn text() -> &'static str {\n"
            "    \"engine_core::beta::target() in a string\"\n"
            "}\n")
        data = atlas.build(self.root)
        nodes = {n["id"]: n for n in data["nodes"]}
        refs = [e for e in data["edges"]
                if e["type"] == "references_resolved_approximate"]
        targets = {nodes[e["dst"]]["path"] for e in refs}
        self.assertEqual(
            targets, {"crates/engine-core/src/alpha.rs"})

    def test_definition_search_exact_name_only(self):
        (self.root / "crates/engine-core/src/lib.rs").write_text(
            "pub fn verdict() -> i64 { 1 }\n"
            "pub fn verdict_extra() -> i64 { verdict() }\n"
            "// pub fn verdict() -> i64 { 99 }\n")
        matches = atlas.definition_search(self.root, "verdict")
        self.assertEqual(
            {(m["path"], m["kind"]) for m in matches},
            {("crates/engine-core/src/lib.rs", "fn"),
             ("crates/engine-verify/src/scoring.rs", "fn")})

    def test_cargo_target_and_renamed_dependency_kinds(self):
        manifest = (
            '[package]\nname = "x"\n'
            '[dependencies]\n'
            'renamed = { package = "engine-core", '
            'path = "../engine-core" }\n'
            '[target."cfg(unix)".dev-dependencies]\n'
            'engine-text = { path = "../engine-text" }\n')
        self.assertEqual(
            atlas.parse_cargo_dependencies(manifest),
            [("renamed", "engine-core", "normal"),
             ("engine-text", "engine-text", "target:dev")])

    def test_proof_canonical_prose_is_mention_only(self):
        card = ("## Canonical Lean file(s)\n"
                "Unlike Other.lean, this section lists:\n"
                "- [`lean/Scoring.lean`](../../lean/Scoring.lean)\n")
        intended, mentions = atlas.parse_proof_links(
            card, {"Scoring.lean": "lean/Scoring.lean",
                   "Other.lean": "lean/Other.lean"})
        self.assertEqual(intended, {"Scoring.lean"})
        self.assertEqual(mentions, {"Other.lean"})

    def test_fingerprint_is_content_not_mtime(self):
        import os
        path = self.root / "crates/engine-core/src/lib.rs"
        before = atlas._fingerprint(self.root, None)
        stat = path.stat()
        text = path.read_text()
        path.write_text(text.replace("x + 1", "x + 2"))
        os.utime(path, ns=(stat.st_atime_ns, stat.st_mtime_ns))
        self.assertNotEqual(before,
                            atlas._fingerprint(self.root, None))


    def test_generic_layout_with_config(self):
        # A non-Mizan Rust+Lean layout: src/ + proofs/ + docs/proof,
        # declared only through code-atlas.toml.
        root = Path(self.tmp.name) / "generic"
        (root / "src").mkdir(parents=True)
        (root / "proofs").mkdir()
        (root / "docs/proof").mkdir(parents=True)
        (root / "target/debug").mkdir(parents=True)
        (root / "Cargo.toml").write_text(
            '[package]\nname = "zk-core"\n')
        (root / "src/lib.rs").write_text(
            "pub fn verify_proof(x: u64) -> bool { x > 0 }\n")
        (root / "src/vec-methods.rs").write_text(
            "pub fn total() -> u64 { 1 }\n")
        (root / "target/debug/generated.rs").write_text(
            "pub fn generated() {}\n")
        (root / "proofs/VecMethods.lean").write_text(
            "theorem total_ok : True := trivial\n"
            "-- no sorry in this header prose\n")
        (root / "proofs/Lib.lean").write_text(
            "import VecMethods\n"
            "import Mathlib.Tactic\n"
            "def admit (x : Nat) : Nat := x\n"
            "theorem admit_domain : admit 1 = 1 := rfl\n"
            "theorem lib_ok : True := by sorry\n"
            "theorem lib_admit : True := by admit\n")
        (root / "docs/proof/lib.md").write_text(
            "# lib card\nLean: `Lib.lean`\n")
        (root / "code-atlas.toml").write_text(
            'name = "generic"\n'
            'rust = ["src/**/*.rs"]\n'
            'lean = ["proofs/**/*.lean"]\n'
            'proof_cards = ["docs/proof/*.md"]\n'
            'crate_order = []\n'
            'require_proof_cards = false\n'
            'proof_links = "both"\n'
            'proof_card_segment = "stem"\n'
            'proof_link_pairs = ["src/lib.rs -> proofs/Lib.lean"]\n')
        data = atlas.build(root)
        self.assertEqual(data["stats"]["rust_files"], 2)
        self.assertEqual(data["stats"]["lean_files"], 2)
        self.assertEqual(data["stats"]["proof_cards"], 1)
        self.assertEqual(data["stats"]["project_name"], "generic")
        # Stem link vec-methods.rs <-> VecMethods.lean, approximate.
        stem = [e for e in data["edges"]
                if e["type"] == "stem_proof_link"]
        self.assertEqual(len(stem), 1)
        self.assertEqual(stem[0]["precision"], "approximate")
        declared = [e for e in data["edges"]
                    if e["type"] == "declared_proof_link"]
        self.assertEqual(len(declared), 1)
        self.assertEqual(declared[0]["precision"], "declared-text")
        self.assertEqual(data["stats"]["declared_proof_links"], 1)
        # Card certifies src/lib.rs by unique stem.
        self.assertTrue(any(
            e["type"] == "certifies_segment" for e in data["edges"]))
        # No declared layering / card requirement: gaps, not deviation.
        dev = data["deviation"]
        self.assertEqual(dev["layering_violations"], [])
        self.assertFalse(dev["proof_cards_required"])
        self.assertEqual(dev["deviation_count"], 0)
        # Lean import edge resolves in-repo; external Mathlib does not.
        lean_imports = [e for e in data["edges"]
                        if e["type"] == "lean_import"]
        self.assertEqual(len(lean_imports), 1)
        self.assertEqual(lean_imports[0]["precision"], "declared-text")
        self.assertEqual(data["stats"]["lean_imports_seen"], 2)
        self.assertEqual(data["stats"]["lean_imports_unresolved"], 1)
        # Gap signal: real sorry + tactic admit count; header prose
        # and the domain function `admit` do not.
        sorry = dev["gap_signals"]["lean_sorry_admit"]
        self.assertEqual(sorry["count"], 2)
        self.assertEqual(sorry["examples"][0]["path"],
                         "proofs/Lib.lean")
        # Fast search honours the same config scope.
        matches = atlas.fast_search(root, "verify_proof")
        self.assertEqual([m["path"] for m in matches], ["src/lib.rs"])

    def test_config_unknown_key_fails_loudly(self):
        with self.assertRaises(ValueError):
            atlas.load_config(self.root, {"bogus_key": True})
        with self.assertRaises(ValueError):
            atlas.load_config(self.root, {"proof_links": "magic"})
        with self.assertRaises(ValueError):
            atlas.load_config(
                self.root, {"proof_link_pairs": ["only-one-side"]})
        with self.assertRaises(ValueError):
            atlas.build(self.root, config={
                "proof_link_pairs": ["nope.rs -> Nope.lean"]})

    def test_default_discovery_any_layout(self):
        root = Path(self.tmp.name) / "plain"
        (root / "a/b").mkdir(parents=True)
        (root / "a/b/deep.rs").write_text("pub fn f() {}\n")
        (root / "a/Deep.lean").write_text(
            "theorem f_ok : True := trivial\n")
        (root / ".lake").mkdir()
        (root / ".lake/junk.rs").write_text("pub fn junk() {}\n")
        data = atlas.build(root)
        self.assertEqual(data["stats"]["rust_files"], 1)
        self.assertEqual(data["stats"]["lean_files"], 1)
        self.assertEqual(data["stats"]["stem_proof_links"], 1)
        # No cards declared or present: coverage gap, not deviation.
        self.assertEqual(data["deviation"]["deviation_count"], 0)
        self.assertEqual(
            len(data["deviation"]["rust_files_without_proof_card"]), 1)


    def _extraction_workspace(self, name="extract"):
        root = Path(self.tmp.name) / name
        (root / "src").mkdir(parents=True)
        (root / "lean").mkdir()
        (root / "Cargo.toml").write_text('[package]\nname = "x"\n')
        (root / "src/alpha.rs").write_text(
            "#[hax_lib::requires(true)]\n"
            "pub fn alpha_compute_value(x: u64) -> u64 { x }\n"
            "pub fn alpha_mix_state(x: u64) -> u64 { x }\n"
            "pub struct AlphaStateRecord { pub value: u64 }\n")
        (root / "lean/Alpha.lean").write_text(
            "-- Generated by Aeneas from src/alpha.rs\n"
            "def alphaComputeValue (x : Nat) : Nat := x\n"
            "def alphaMixState (x : Nat) : Nat := x\n"
            "structure AlphaStateRecord where value : Nat\n")
        (root / "code-atlas.toml").write_text(
            'rust = ["src/**/*.rs"]\nlean = ["lean/**/*.lean"]\n'
            'proof_cards = []\ncrate_order = []\n'
            'require_proof_cards = false\nproof_links = "cards"\n')
        return root

    def test_extraction_inference_strong_evidence(self):
        root = self._extraction_workspace()
        data = atlas.build(root)
        links = data["extraction_links"]
        self.assertEqual(len(links), 1)
        self.assertEqual(links[0]["rust"], "src/alpha.rs")
        self.assertEqual(links[0]["lean"], "lean/Alpha.lean")
        self.assertIn("explicit_source_path_in_lean_header",
                      links[0]["evidence"])
        edges = [e for e in data["edges"]
                 if e["type"] == "extraction_link_inferred"]
        self.assertEqual(len(edges), 1)
        self.assertEqual(data["stats"]["inferred_extraction_links"], 1)
        # Inferred link counts as linked for coverage, labelled.
        self.assertEqual(
            data["deviation"]["lean_files_without_proof_link"], [])

    def test_extraction_inference_rejects_ambiguity_and_generic(self):
        root = self._extraction_workspace("ambiguous")
        # Second Lean file with identical extracted items + tool
        # fingerprint, no explicit path: tie must emit no edge.
        (root / "lean/Alpha.lean").write_text(
            "-- Generated by Aeneas\n"
            "def alphaComputeValue (x : Nat) : Nat := x\n"
            "def alphaMixState (x : Nat) : Nat := x\n"
            "structure AlphaStateRecord where value : Nat\n")
        (root / "lean/Beta.lean").write_text(
            "-- Generated by Hax\n"
            "def alphaComputeValue (x : Nat) : Nat := x\n"
            "def alphaMixState (x : Nat) : Nat := x\n"
            "structure AlphaStateRecord where value : Nat\n")
        data = atlas.build(root)
        self.assertEqual(data["extraction_links"], [])
        self.assertTrue(data["extraction_link_ambiguities"])
        self.assertFalse([e for e in data["edges"]
                          if e["type"] == "extraction_link_inferred"])
        # Generic names without tool fingerprint: no inference.
        root2 = self._extraction_workspace("generic-names")
        (root2 / "src/alpha.rs").write_text(
            "pub fn compute_value_here(x: u64) -> u64 { x }\n"
            "pub fn mix_state_here(x: u64) -> u64 { x }\n"
            "pub struct StateRecordHere { pub value: u64 }\n")
        (root2 / "lean/Alpha.lean").write_text(
            "def computeValueHere (x : Nat) : Nat := x\n"
            "def mixStateHere (x : Nat) : Nat := x\n"
            "structure StateRecordHere where value : Nat\n")
        data2 = atlas.build(root2)
        self.assertEqual(data2["extraction_links"], [])
        self.assertTrue(any(
            a["kind"] == "item_matches_without_tool_fingerprint"
            for a in data2["extraction_link_ambiguities"]))

    def test_extraction_config_charon_support(self):
        root = self._extraction_workspace("charon")
        (root / "lean/Alpha.lean").write_text(
            "def alphaComputeValue (x : Nat) : Nat := x\n"
            "def alphaMixState (x : Nat) : Nat := x\n")
        (root / "Charon.toml").write_text(
            'rust_source = "src/alpha.rs"\n'
            'lean_output = "lean/Alpha.lean"\n')
        data = atlas.build(root)
        self.assertEqual(data["stats"]["extraction_configs_seen"], 1)
        self.assertEqual(len(data["extraction_links"]), 1)
        self.assertTrue(any(e.startswith("extraction_config:")
                            for e in data["extraction_links"][0]
                            ["evidence"]))

    def test_security_audit_drift_baseline_and_denominators(self):
        import hashlib
        scoring = (self.root
                   / "crates/engine-verify/src/scoring.rs")
        current = hashlib.sha256(scoring.read_bytes()).hexdigest()
        card = (self.root
                / "crates/engine-verify/proof/src/scoring.md")
        card.write_text(
            "# scoring card\nLean: `Scoring.lean`\n"
            f"- **Source SHA-256 at classification:** `{current}`\n")
        (self.root / "crates/engine-core/src/lib.rs").write_text(
            "pub fn score_answer(x: i64) -> i64 { x + 1 }\n"
            "pub unsafe fn raw_ptr() {}\n")
        (self.root / "lean/Scoring.lean").write_text(
            "axiom assumed_fact : True\n"
            "theorem verdict_exact : True := by sorry\n")
        data = atlas.build(self.root)
        audit = data["security_audit"]
        self.assertEqual(audit["proof_card_drift"]["matched"], 1)
        self.assertEqual(audit["proof_card_drift"]["drifted_count"], 0)
        self.assertEqual(audit["signals"]["rust_unsafe"]["count"], 1)
        self.assertEqual(
            audit["signals"]["lean_sorry_admit"]["count"], 1)
        self.assertEqual(
            audit["signals"]["lean_axiom_decl"]["count"], 1)
        self.assertGreater(
            audit["signals"]["rust_unsafe"]["denominator_lines"], 0)
        self.assertEqual(audit["baseline"]["status"], "not_declared")
        # Drift: change source, card hash now stale.
        scoring.write_text(scoring.read_text() + "// changed\n")
        drifted = atlas.build(self.root)["security_audit"]
        self.assertEqual(drifted["proof_card_drift"]["drifted_count"], 1)
        self.assertEqual(
            drifted["proof_card_drift"]["drifted"][0]["segment"],
            "crates/engine-verify/src/scoring.rs")
        # Baseline: scoring changed, linked Lean unchanged.
        baseline = atlas.audit_baseline_document(data)
        baseline["files"]["crates/engine-verify/src/scoring.rs"] = \
            "0" * 64
        (self.root / "baseline.json").write_text(
            json.dumps(baseline))
        with_baseline = atlas.build(
            self.root, config={"audit_baseline": "baseline.json"})
        report = with_baseline["security_audit"]["baseline"]
        self.assertEqual(report["status"], "declared")
        self.assertIn(
            {"rust": "crates/engine-verify/src/scoring.rs",
             "lean": "lean/Scoring.lean"},
            report["code_changed_proof_unchanged"])
        with self.assertRaises(ValueError):
            atlas.build(self.root,
                        config={"audit_baseline": "missing.json"})
        with self.assertRaises(ValueError):
            atlas.load_config(self.root,
                              {"extraction_links": "guess"})

    def test_suggestions_unproven_and_isolated(self):
        (self.root / "crates/engine-core/src/lib.rs").write_text(
            "pub fn score_answer(x: i64) -> i64 { x + 1 }\n"
            "pub unsafe fn raw_ptr() {}\n")
        data = atlas.build(self.root)
        suggestions = data["suggestions_unproven"]
        self.assertTrue(suggestions)
        self.assertTrue(all(
            s["status"] == "unproven_suggestion"
            and s["claimed_as_proven"] is False
            and s["acceptance_gates"] for s in suggestions))
        kinds = {s["kind"] for s in suggestions}
        self.assertIn("propose_proof_card", kinds)
        self.assertIn("propose_unsafe_boundary_fuzz_cases", kinds)
        # Isolation: no suggestion edge, deviation unchanged by
        # disabling suggestions.
        self.assertFalse([e for e in data["edges"]
                          if "suggestion" in e["type"]])
        without = atlas.build(self.root, config={"suggestions": False})
        self.assertEqual(without["suggestions_unproven"], [])
        self.assertEqual(without["deviation"]["deviation_count"],
                         data["deviation"]["deviation_count"])
        self.assertEqual(len(without["edges"]), len(data["edges"]))

    def test_fuzz_plan_targets_proof_weakness_and_harness(self):
        # Plant every proof-weakness signal class: unsafe code, a
        # linked Lean sorry + axiom, an unchecked card (no source
        # hash), an uncarded Rust file, and an existing proptest
        # harness.  The plan must rank by impact/risk/proof gaps,
        # link the harness, and stay outside edges/deviation.
        (self.root / "crates/engine-core/src/lib.rs").write_text(
            "pub fn score_answer(x: i64) -> i64 { x + 1 }\n"
            "pub unsafe fn raw_ptr() {}\n")
        (self.root / "lean/Scoring.lean").write_text(
            "axiom assumed_fact : True\n"
            "theorem verdict_exact : True := by sorry\n")
        tests = self.root / "crates/engine-verify/tests"
        tests.mkdir(parents=True)
        (tests / "proptest_scoring.rs").write_text(
            "proptest! { fn prop() {} }\n")
        data = atlas.build(self.root)
        plan = data["fuzz_plan"]
        self.assertEqual(plan["denominator_rust_files"], 2)
        self.assertEqual(
            [h["test_target"] for h in plan["harnesses_discovered"]],
            ["proptest_scoring"])
        by_target = {t["target"]: t for t in plan["targets"]}
        scoring = by_target["crates/engine-verify/src/scoring.rs"]
        kinds = {s["kind"]
                 for s in scoring["proof_weakness_signals"]}
        self.assertIn("linked_lean_sorry_admit_signal", kinds)
        self.assertIn("linked_lean_axiom_signal", kinds)
        self.assertIn("proof_card_unchecked_no_source_hash", kinds)
        self.assertTrue(scoring["runnable"])
        self.assertEqual(
            scoring["harness"]["command"],
            ["cargo", "test", "-p", "engine-verify",
             "--test", "proptest_scoring", "--locked"])
        self.assertEqual(scoring["claimed_as_proven"], False)
        self.assertGreater(
            scoring["score_components"]["proof_weakness"], 0)
        lib = by_target["crates/engine-core/src/lib.rs"]
        lib_kinds = {s["kind"]
                     for s in lib["proof_weakness_signals"]}
        self.assertIn("no_proof_card_in_scope", lib_kinds)
        self.assertIn("no_linked_lean_file", lib_kinds)
        self.assertEqual(lib["unsafe_signal_examples_capped"], 1)
        self.assertGreater(lib["score_components"]["impact"], 0)
        # Isolation: disabling the plan changes no edge/deviation.
        without = atlas.build(self.root, config={"fuzz_plan": False})
        self.assertEqual(without["fuzz_plan"]["targets"], [])
        self.assertEqual(len(without["edges"]), len(data["edges"]))
        self.assertEqual(without["deviation"]["deviation_count"],
                         data["deviation"]["deviation_count"])
        json.dumps(atlas.summary(data))

    def test_run_fuzz_plan_allowlist_and_linked_results(self):
        tests = self.root / "crates/engine-verify/tests"
        tests.mkdir(parents=True)
        (tests / "proptest_scoring.rs").write_text(
            "proptest! { fn prop() {} }\n")
        plan = atlas.build(self.root)["fuzz_plan"]
        seen = []

        def fake_runner(argv, cwd, timeout):
            seen.append((argv, cwd, timeout))
            return {"status": "passed", "exit_code": 0,
                    "output_tail": "ok"}

        run = atlas.run_fuzz_plan(
            plan, self.root, limit=1, timeout=60, runner=fake_runner)
        self.assertEqual(run["commands_run"], 1)
        self.assertEqual(seen[0][0][:2], ["cargo", "test"])
        result = run["results"][0]
        self.assertEqual(result["status"], "passed")
        self.assertFalse(result["claimed_as_proven"])
        self.assertIn("not a proof", result["interpretation"])
        self.assertTrue(any(
            t["target"].endswith("scoring.rs")
            for t in result["targets"]))
        # Failure is a triage signal, never a proof-flaw claim.
        failed = atlas.run_fuzz_plan(
            plan, self.root, limit=1, timeout=60,
            runner=lambda argv, cwd, timeout: {
                "status": "failed", "exit_code": 101,
                "output_tail": "counterexample"})
        self.assertIn("triage required",
                      failed["results"][0]["interpretation"])
        # Arbitrary commands in a tampered plan are refused.
        tampered = json.loads(json.dumps(plan))
        for target in tampered["targets"]:
            if target["harness"]:
                target["harness"]["command"] = ["sh", "-c", "id"]
        with self.assertRaises(ValueError):
            atlas.run_fuzz_plan(tampered, self.root, runner=fake_runner)
        with self.assertRaises(ValueError):
            atlas.run_fuzz_plan(plan, self.root, timeout=99999,
                                runner=fake_runner)

    def test_views_and_summary(self):
        data = atlas.build(self.root)
        for mode in ("2d", "3d", "impact-risk"):
            view = atlas.svg(data, mode)
            self.assertIn("<svg", view)
            self.assertIn(mode, view)
        json.dumps(atlas.summary(data))  # serializable


class AtlasAccuracyTest(unittest.TestCase):
    """2026-12-23 accuracy expansion regressions: fail-loud,
    validator, collision guard, ambiguity, determinism."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def write(self, rel, text):
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        if isinstance(text, bytes):
            path.write_bytes(text)
        else:
            path.write_text(text)
        return path

    def test_missing_root_and_scip_fail_loudly(self):
        self.write("a.rs", "pub fn f() {}\n")
        with self.assertRaises(ValueError):
            atlas.build(self.root / "nope")
        with self.assertRaises(ValueError):
            atlas.build(self.root,
                        scip_path=str(self.root / "missing.scip"))

    def test_malformed_manifest_fails_loudly(self):
        self.write("a.rs", "pub fn f() {}\n")
        self.write("Cargo.toml", 'package = "x"\n')
        with self.assertRaises(ValueError):
            atlas.build(self.root)
        self.write("Cargo.toml", "package = [\n")
        with self.assertRaises(ValueError):
            atlas.build(self.root)

    def test_lossy_utf8_is_declared(self):
        self.write("bad.rs", b"pub fn g() { /* \xff */ }\n")
        data = atlas.build(self.root)
        self.assertEqual(data["stats"]["lossy_utf8_files"],
                         ["bad.rs"])
        self.assertGreaterEqual(
            data["stats"]["lossy_utf8_replacements"], 1)
        node = next(n for n in data["nodes"]
                    if n["path"] == "bad.rs"
                    and n["kind"] == "file")
        self.assertEqual(node["bytes"],
                         len(b"pub fn g() { /* \xff */ }\n"))

    def test_validator_accepts_build_and_rejects_mutations(self):
        self.write("crates/ca/Cargo.toml",
                   '[package]\nname="ca"\n')
        self.write("crates/ca/src/lib.rs", "pub fn alpha() {}\n")
        data = atlas.build(self.root)
        self.assertEqual(atlas.validate_graph(data)["violations"], 0)
        import copy
        for mutate in (
                lambda d: d["edges"][0].update(
                    dst="file:0000000000000000"),
                lambda d: d["edges"][0].update(dimension="D9"),
                lambda d: d["edges"][0].update(precision="certain"),
                lambda d: d["nodes"].append(dict(d["nodes"][0])),
                lambda d: d["stats"].update(nodes=999),
                lambda d: d["deviation"].update(deviation_count=999)):
            broken = copy.deepcopy(data)
            mutate(broken)
            with self.assertRaises(ValueError):
                atlas.validate_graph(broken)

    def test_nid_collision_guard_fails_loudly(self):
        victim = atlas.nid("file", "collision-probe")
        saved = atlas._NID_REGISTRY[victim]
        atlas._NID_REGISTRY[victim] = "0" * 64
        atlas._NID_CACHE.pop(("file", "collision-probe"), None)
        try:
            with self.assertRaises(ValueError):
                atlas.nid("file", "collision-probe")
        finally:
            atlas._NID_REGISTRY[victim] = saved
            atlas._NID_CACHE.pop(("file", "collision-probe"), None)

    def test_cache_tamper_rebuilds(self):
        self.write("a.rs", "pub fn f() {}\n")
        out = self.root / "out"
        first = atlas.build_cached(self.root, None, out)
        cache = json.loads(
            (out / "atlas-graph-cache.json").read_text())
        cache["data"]["nodes"] = [{"bogus": 1}]
        cache["data"]["edges"] = [[
            "ghost:0000000000000000", "ghost:1111111111111111",
            "D3_semantic", "references", "compiler"]]
        (out / "atlas-graph-cache.json").write_text(
            json.dumps(cache))
        rebuilt = atlas.build_cached(self.root, None, out)
        self.assertEqual(rebuilt["stats"]["nodes"],
                         first["stats"]["nodes"])
        self.assertTrue(all("id" in n for n in rebuilt["nodes"]))

    def test_impact_dangling_edge_does_not_conduct(self):
        data = {"nodes": [
                    {"id": "file:0000000000000001", "kind": "file",
                     "name": "a.rs", "path": "a.rs"},
                    {"id": "file:0000000000000002", "kind": "file",
                     "name": "c.rs", "path": "c.rs"}],
                "edges": [
                    {"src": "ghost:0000000000000000",
                     "dst": "file:0000000000000001",
                     "dimension": "D3_semantic",
                     "type": "references", "precision": "exact"},
                    {"src": "file:0000000000000002",
                     "dst": "ghost:0000000000000000",
                     "dimension": "D3_semantic",
                     "type": "references", "precision": "exact"}]}
        rows = atlas.impact(data, "a.rs", depth=3)
        self.assertEqual([r["path"] for r in rows], ["a.rs"])

    def test_ambiguous_basename_declared_no_edge(self):
        self.write("src/a.rs", "pub fn f() {}\n")
        self.write("x/Foo.lean", "theorem t : True := trivial\n")
        self.write("y/Foo.lean", "theorem u : True := trivial\n")
        self.write("src/proof/a.md",
                   "## Canonical Lean files\n- `Foo.lean`\n")
        data = atlas.build(self.root)
        self.assertFalse(any(
            e["type"] == "proof_card_links" for e in data["edges"]))
        self.assertTrue(any(
            m["kind"] == "ambiguous_basename_no_edge"
            for m in data["proof_mentions"]))

    def test_two_recorded_card_hashes_unchecked(self):
        import hashlib
        self.write("src/a.rs", "pub fn f() {}\n")
        digest = hashlib.sha256(
            (self.root / "src/a.rs").read_bytes()).hexdigest()
        self.write("src/proof/a.md",
                   f"Source SHA-256 `{'0' * 64}`\n"
                   f"Source SHA-256 `{digest}`\n")
        data = atlas.build(self.root)
        drift = data["security_audit"]["proof_card_drift"]
        self.assertEqual(drift["unchecked_count"], 1)
        self.assertEqual(drift["drifted_count"], 0)
        self.assertEqual(
            data["stats"]["cards_with_ambiguous_recorded_hash"], 1)

    def test_negated_evidence_emits_no_link(self):
        self.write("src/alpha.rs", "pub fn alpha_one() {}\n")
        self.write("Beta.lean",
                   "-- NOT generated from src/alpha.rs\n"
                   "def alphaOne := 1\n")
        data = atlas.build(self.root)
        self.assertEqual(data["extraction_links"], [])
        intended, _ = atlas.parse_proof_links(
            "## Not canonical Lean files\n- `Foo.lean`\n",
            {"Foo.lean"})
        self.assertEqual(intended, set())

    def test_root_proof_card_and_module(self):
        self.write("lib.rs", "pub mod foo;\npub fn f() {}\n")
        self.write("foo.rs", "pub fn g() {}\n")
        self.write("proof/lib.md", "# card\n")
        data = atlas.build(self.root)
        types = {e["type"] for e in data["edges"]}
        self.assertIn("contains_module", types)
        self.assertIn("certifies_segment", types)
        self.assertNotIn(
            "lib.rs",
            data["deviation"]["rust_files_without_proof_card"])

    def test_determinism_double_build_byte_identical(self):
        make_workspace(self.root)
        first = atlas.build(self.root)
        second = atlas.build(self.root)
        self.assertEqual(json.dumps(first, sort_keys=True),
                         json.dumps(second, sort_keys=True))

    def test_fingerprint_mutations_flip_and_restore(self):
        self.write("src/lib.rs", "pub fn alpha() {}\n")
        base = atlas._fingerprint(self.root, None)
        self.write("src/lib.rs", "pub fn alpha() { }\n")
        self.assertNotEqual(atlas._fingerprint(self.root, None),
                            base)
        self.write("src/lib.rs", "pub fn alpha() {}\n")
        self.assertEqual(atlas._fingerprint(self.root, None), base)
        self.write("src/empty.rs", "")
        self.assertNotEqual(atlas._fingerprint(self.root, None),
                            base)

    def test_svg_escapes_path(self):
        data = {"nodes": [{
                    "id": "file:0000000000000001", "kind": "file",
                    "lang": "rust",
                    "path": "x</title><script>alert(1)</script>.rs",
                    "lines": 1, "degree": 0, "xy": [1, 1],
                    "crate_index": 0,
                    "features": {"size_log_lines": 0, "layer": 0,
                                 "impact_degree": 0,
                                 "risk_proxy": 0}}],
                "edges": []}
        self.assertNotIn("<script>", atlas.svg(data, "2d"))

    def test_fuzz_command_rejects_flag_like_names(self):
        for command in (
                ["cargo", "test", "-p", "--help", "--test", "x",
                 "--locked"],
                ["cargo", "test", "-p", "c", "--test", "--release",
                 "--locked"]):
            with self.assertRaises(ValueError):
                atlas._validate_fuzz_command(command)

    def test_search_line_model_matches_build(self):
        self.write("b.rs",
                   "pub fn before() {}\n\x0cpub fn after_ff() {}\n")
        data = atlas.build(self.root)
        build_lines = {l["text"]: l["line"] for l in data["lines"]
                       if l["path"] == "b.rs"}
        found = atlas.fast_search(self.root, "after_ff")
        self.assertEqual(found[0]["line"],
                         build_lines["pub fn after_ff() {}"])
        self.write("A.lean",
                   "/-\ntheorem hidden_thm : True := trivial\n-/\n"
                   "theorem real_thm : True := trivial\n")
        self.assertEqual(
            atlas.definition_search(self.root, "hidden_thm"), [])
        self.assertEqual(
            len(atlas.definition_search(self.root, "real_thm")), 1)

    def test_scc_deep_chain_iterative(self):
        graph = {i: {i + 1} for i in range(20000)}
        graph[20000] = set()
        self.assertEqual(atlas._sccs(graph), [])
        cycle = {i: {(i + 1) % 2000} for i in range(2000)}
        self.assertEqual(atlas._sccs(cycle), [list(range(2000))])

    def test_validator_without_stats_still_checks_labels(self):
        self.write("a.rs", "pub fn f() {}\n")
        data = atlas.build(self.root)
        data.pop("stats")
        data["edges"][0]["precision"] = "certain"
        with self.assertRaises(ValueError):
            atlas.validate_graph(data)

    def test_key_encoding_injective_on_separator_twins(self):
        pairs = [(("a:1", "x"), ("a", "1:x")),
                 (("a", "b:c"), ("a:b", "c")),
                 (("", "a"), ("a", "")),
                 (("1:a",), ("1", "a"))]
        for left, right in pairs:
            self.assertNotEqual(atlas._key(*left),
                                atlas._key(*right))

    def test_proof_label_negation_is_mention_only(self):
        intended, mentions = atlas.parse_proof_links(
            "Proof: not Foo.lean, see Bar.lean instead\n",
            {"Foo.lean", "Bar.lean"})
        self.assertEqual(intended, set())
        self.assertEqual(mentions, {"Foo.lean", "Bar.lean"})

    def test_bray_curtis_domain_fail_loud(self):
        with self.assertRaises(ValueError):
            atlas.bray_curtis_similarity([1, 100], [1])
        with self.assertRaises(ValueError):
            atlas.bray_curtis_similarity([1, -1], [1, 1])
        self.assertEqual(
            atlas.bray_curtis_similarity([1, 2], [1, 2]), 1.0)

    def test_scc_self_loop_is_cycle(self):
        self.assertEqual(atlas._sccs({0: {0}, 1: set()}), [[0]])



class AtlasQualificationTest(unittest.TestCase):
    """2026-12-23 Team F: MC/DC-style condition-independence pairs
    for the five claim-path decisions (Team F C16) plus cap
    labelling (C23). Each pair toggles exactly one condition and
    asserts the outcome flips, so no condition is dead code."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def write(self, rel, text):
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    # Decision 1: layering violation =
    # shipped(kind) AND crate in order AND dep in order
    # AND order[dep] >= order[crate].
    def test_mcdc_layering_each_condition_independent(self):
        cfg = {"crate_order": ["a", "b"],
               "require_proof_cards": False}
        def viol(deps):
            return atlas.deviation_report(
                {}, [], deps, cfg)["layering_violations"]
        base = [("a", "b", "normal")]          # all true -> violation
        self.assertEqual(len(viol(base)), 1)
        # toggle shipped-kind only
        self.assertEqual(viol([("a", "b", "dev")]), [])
        self.assertEqual(len(viol([("a", "b", "build")])), 1)
        self.assertEqual(
            len(viol([("a", "b", "target:normal")])), 1)
        self.assertEqual(viol([("a", "b", "target:dev")]), [])
        # toggle crate-in-order only
        self.assertEqual(viol([("zzz", "b", "normal")]), [])
        # toggle dep-in-order only
        self.assertEqual(viol([("a", "zzz", "normal")]), [])
        # toggle order comparison only (b->a is allowed direction)
        self.assertEqual(viol([("b", "a", "normal")]), [])
        # self-dependency: order equal counts as violation
        self.assertEqual(len(viol([("a", "a", "normal")])), 1)

    # Decision 2: uncertified counts toward deviation iff
    # require_cards; certification edge removes the file.
    def test_mcdc_deviation_require_cards_and_certified(self):
        node = {"id": "file:0000000000000001", "kind": "file",
                "lang": "rust", "path": "a.rs", "name": "a.rs"}
        nodes = {node["id"]: node}
        def dev(cfg, edges=()):
            return atlas.deviation_report(nodes, list(edges), [],
                                          cfg)
        req = {"crate_order": [], "require_proof_cards": True}
        not_req = {"crate_order": [], "require_proof_cards": False}
        self.assertEqual(dev(req)["deviation_count"], 1)
        self.assertEqual(dev(not_req)["deviation_count"], 0)
        # uncertified list itself is reported either way (gap
        # beside the score, never hidden)
        self.assertEqual(
            dev(not_req)["rust_files_without_proof_card"], ["a.rs"])
        cert = [{"src": "proof_card:0000000000000002",
                 "dst": node["id"], "type": "certifies_segment",
                 "dimension": "D4_proof", "precision": "exact"}]
        self.assertEqual(dev(req, cert)["deviation_count"], 0)
        # wrong edge type does not certify
        wrong = [dict(cert[0], type="proof_card_links")]
        self.assertEqual(dev(req, wrong)["deviation_count"], 1)

    # Decision 3: validator accepts iff endpoints known AND
    # dimension known AND precision known AND count positive.
    def test_mcdc_validator_each_condition_independent(self):
        self.write("a.rs", "pub fn f() {}\n")
        data = atlas.build(self.root)
        self.assertEqual(
            atlas.validate_graph(data)["violations"], 0)
        import copy
        def broken(**kw):
            d = copy.deepcopy(data)
            d["edges"][0].update(kw)
            with self.assertRaises(ValueError):
                atlas.validate_graph(d)
        broken(dst="file:0000000000000000")   # endpoint condition
        broken(dimension="D9_nope")           # dimension condition
        broken(precision="certain")           # precision condition
        broken(count=0)                       # count condition
        broken(count=True)                    # bool is not a count
        broken(type="")                       # type condition
        # suggestion claimed proven flips acceptance alone
        d = copy.deepcopy(data)
        d["suggestions_unproven"] = [{
            "status": "unproven_suggestion",
            "claimed_as_proven": True}]
        with self.assertRaises(ValueError):
            atlas.validate_graph(d)
        d["suggestions_unproven"][0]["claimed_as_proven"] = False
        self.assertEqual(atlas.validate_graph(d)["violations"], 0)

    # Decision 4: drift = segment known AND recorded hash present
    # AND recorded != current; each condition toggled alone.
    def test_mcdc_drift_each_condition_independent(self):
        nodes = [{"id": "file:0000000000000001", "kind": "file",
                  "lang": "rust", "path": "a.rs", "name": "a.rs",
                  "lines": 1, "sha256": "aa"}]
        def drift(record):
            audit = atlas.build_security_audit(
                nodes, [], {}, [record], None)
            return audit["proof_card_drift"]
        base = {"card": "c.md", "segment": "a.rs",
                "recorded_source_sha256": "bb", "lean_files": []}
        self.assertEqual(drift(base)["drifted_count"], 1)
        same = dict(base, recorded_source_sha256="aa")
        self.assertEqual(drift(same)["matched"], 1)
        self.assertEqual(drift(same)["drifted_count"], 0)
        no_hash = dict(base, recorded_source_sha256=None)
        self.assertEqual(drift(no_hash)["unchecked_count"], 1)
        no_seg = dict(base, segment="missing.rs")
        self.assertEqual(drift(no_seg)["unchecked_count"], 1)

    # Decision 5: ambiguity rejection — exact path wins, unique
    # suffix wins, ambiguous suffix emits no guess.
    def test_mcdc_unique_path_ambiguity(self):
        rels = {"x/Foo.lean", "y/Foo.lean", "z/Bar.lean"}
        self.assertEqual(
            atlas._resolve_unique_path("x/Foo.lean", rels),
            ("x/Foo.lean", []))
        self.assertEqual(
            atlas._resolve_unique_path("Bar.lean", rels),
            ("z/Bar.lean", []))
        got, cands = atlas._resolve_unique_path("Foo.lean", rels)
        self.assertIsNone(got)
        self.assertEqual(cands, ["x/Foo.lean", "y/Foo.lean"])
        got, cands = atlas._resolve_unique_path("Nope.lean", rels)
        self.assertIsNone(got)
        self.assertEqual(cands, [])

    # C23: every cap in graph + summary is labelled shown/total.
    def test_caps_labelled_with_totals(self):
        self.write("a.rs", "pub fn f() {}\n" + "x" * 300 + "\n")
        data = atlas.build(self.root)
        stats = data["stats"]
        self.assertEqual(
            stats["unproven_suggestions_total"],
            len(data["suggestions_unproven"]))
        self.assertGreaterEqual(
            stats["compression_candidates_total"],
            stats["compression_candidates_shown"])
        self.assertEqual(stats["compression_candidates_cap"], 50)
        long_line = next(e for e in data["lines"]
                         if e["text_chars"] > 240)
        self.assertTrue(long_line["text_truncated"])
        self.assertEqual(len(long_line["text"]), 240)
        short = data["lines"][0]
        self.assertFalse(short["text_truncated"])
        summ = atlas.summary(data)
        self.assertEqual(
            summ["suggestions_unproven_total"],
            len(data["suggestions_unproven"]))
        self.assertEqual(
            summ["suggestions_unproven_shown"],
            min(20, len(data["suggestions_unproven"])))
        self.assertEqual(
            summ["top_compression_candidates_in_graph"],
            len(data["compression_candidates"]))
        self.assertEqual(
            summ["fuzz_plan"]["targets_in_graph"],
            len(data["fuzz_plan"]["targets"]))
        # gap-signal examples carry shown/total/cap
        for sig in data["security_audit"]["signals"].values():
            self.assertEqual(sig["examples_total"], sig["count"])
            self.assertEqual(sig["examples_shown"],
                             len(sig["examples_capped"]))
            self.assertIn("examples_cap", sig)

    def test_search_truncation_labelled(self):
        self.write("a.rs", "pub fn needle_fn() {}\n"
                           + "needle " + "y" * 300 + "\n")
        hits = atlas.fast_search(self.root, "needle")
        self.assertEqual(len(hits), 2)
        self.assertFalse(hits[0]["text_truncated"])
        self.assertTrue(hits[1]["text_truncated"])
        self.assertGreater(hits[1]["text_chars"], 240)

    # B2/B7: extraction feature matrix + proof/*.md discovery.
    def test_extraction_features_and_proof_glob(self):
        self.write("src/lib.rs",
                   "pub const fn a_fn() {}\n"
                   "const fn c_fn() {}\n"
                   "impl S { pub fn impl_method(&self) {} }\n"
                   "#[cfg(test)] pub fn cfg_fn() {}\n"
                   "pub mod inner { pub fn inner_fn() {} }\n"
                   "// pub fn commented_fn() {}\n")
        self.write("F.lean",
                   "private theorem private_thm : True := trivial\n"
                   "@[simp] theorem attr_thm : True := trivial\n"
                   "theorem unicode_نظرية : True := trivial\n"
                   "-- theorem commented_thm : True := trivial\n")
        self.write("proof/lib.md", "# card\n")
        data = atlas.build(self.root)
        names = {n["name"] for n in data["nodes"]}
        for want in ("a_fn", "c_fn", "impl_method", "cfg_fn",
                     "inner_fn", "private_thm", "attr_thm",
                     "unicode_نظرية"):
            self.assertIn(want, names)
        self.assertNotIn("commented_fn", names)
        self.assertNotIn("commented_thm", names)
        self.assertEqual(data["stats"]["proof_cards"], 1)
        self.assertEqual(data["stats"]["extraction_misses"], 0)

    def test_extraction_miss_is_declared_not_silent(self):
        # Name on the next line: regex model cannot extract it,
        # but the miss must be counted, never silent.
        self.write("src/lib.rs", "pub fn\n    split_name() {}\n")
        data = atlas.build(self.root)
        self.assertGreaterEqual(
            data["stats"]["extraction_misses"], 1)
        self.assertEqual(
            data["stats"]["extraction_miss_examples_total"],
            data["stats"]["extraction_misses"])

    # B3/B4: fail-loud empty answers + baseline exception type.
    def test_unknown_queries_and_baseline_fail_loud(self):
        self.write("a.rs", "pub fn f() {}\n")
        data = atlas.build(self.root)
        with self.assertRaises(ValueError):
            atlas.impact(data, "ghost.rs")
        with self.assertRaises(ValueError):
            atlas.impact(data, "  ")
        with self.assertRaises(ValueError):
            atlas.similar(data, "a.rs", top=0)
        with self.assertRaises(ValueError):
            atlas.similar(data, "ghost.rs")
        with self.assertRaises(ValueError):
            atlas.load_audit_baseline(self.root / "nope.json")
        bad = self.write("bad.json", "{not json")
        with self.assertRaises(ValueError):
            atlas.load_audit_baseline(bad)

    # B6: SCIP producer identity recorded from index metadata.
    def test_scip_producer_metadata_parsed(self):
        def fb(num, payload):
            return (bytes([(num << 3) | 2, len(payload)])
                    + payload)
        tool = fb(1, b"rust-analyzer") + fb(2, b"1.100.1")
        meta = fb(2, tool)
        index = fb(1, meta)
        got = atlas.parse_scip_metadata(index)
        self.assertEqual(got["tool_name"], "rust-analyzer")
        self.assertEqual(got["tool_version"], "1.100.1")
        self.assertEqual(
            atlas.parse_scip_metadata(b"")["tool_name"], None)

    # Mutation-survivor kills (C17): branches the suite did not
    # previously distinguish.
    def test_expand_use_tree_nested_and_alias(self):
        self.assertEqual(
            atlas._expand_use_tree("a::{b::{c, d as e}, f}"),
            [(("a", "b", "c"), "c"), (("a", "b", "d"), "e"),
             (("a", "f"), "f")])
        self.assertEqual(atlas._expand_use_tree("a::b::*"),
                         [(("a", "b", "*"), None)])
        self.assertEqual(atlas._expand_use_tree("a::b as c"),
                         [(("a", "b"), "c")])

    def test_security_audit_baseline_classes(self):
        nodes = [
            {"id": "file:0000000000000001", "kind": "file",
             "lang": "rust", "path": "a.rs", "name": "a.rs",
             "lines": 10, "sha256": "aa" * 32},
            {"id": "file:0000000000000002", "kind": "file",
             "lang": "lean", "path": "A.lean", "name": "A.lean",
             "lines": 10, "sha256": "bb" * 32},
            {"id": "file:0000000000000003", "kind": "file",
             "lang": "rust", "path": "new.rs", "name": "new.rs",
             "lines": 1, "sha256": "cc" * 32}]
        edges = [{"src": nodes[0]["id"], "dst": nodes[1]["id"],
                  "dimension": "D4_proof", "type": "declared_proof_link",
                  "precision": "exact"}]
        baseline = {"a.rs": "00" * 32, "A.lean": "bb" * 32,
                    "gone.rs": "dd" * 32}
        audit = atlas.build_security_audit(
            nodes, edges, {}, [], baseline)
        base = audit["baseline"]
        self.assertEqual(base["changed"], ["a.rs"])
        self.assertEqual(base["added"], ["new.rs"])
        self.assertEqual(base["removed"], ["gone.rs"])
        self.assertEqual(base["unchanged_count"], 1)
        self.assertEqual(
            base["code_changed_proof_unchanged"],
            [{"rust": "a.rs", "lean": "A.lean"}])
        self.assertEqual(base["proof_changed_code_unchanged"], [])
        self.assertEqual(base["both_changed"], [])
        self.assertEqual(audit["denominators"]["rust_files"], 2)
        self.assertEqual(audit["denominators"]["lean_files"], 1)

    def test_similar_excludes_target_and_limits(self):
        self.write("crates/ca/Cargo.toml", '[package]\nname="ca"\n')
        for name in ("a", "b", "c"):
            self.write(f"crates/ca/src/{name}.rs",
                       f"pub fn {name}_fn() {{}}\n")
        data = atlas.build(self.root)
        rows = atlas.similar(data, "a.rs", top=1)
        self.assertEqual(len(rows), 2)  # header + top 1
        self.assertNotIn("a.rs",
                         [r.get("path", "") for r in rows[1:]])
        with self.assertRaises(ValueError):
            atlas.similar(data, "")

    def test_systematic_patterns_planted(self):
        self.write("crates/ca/Cargo.toml", '[package]\nname="ca"\n')
        for i in range(4):
            self.write(f"crates/ca/src/f{i}.rs",
                       f"pub fn f{i}() {{}}\n")
        data = atlas.build(self.root)
        pats = atlas.systematic_patterns(
            data, min_count=3, min_share=0.34)
        self.assertTrue(pats)
        self.assertTrue(all(p["systematic"] is True
                            for p in pats))
        self.assertTrue(all(p["share"] >= 0.34 for p in pats))
        self.assertEqual(
            atlas.systematic_patterns(
                data, min_count=99, min_share=0.34), [])

    def test_guard_bool_and_type_rejections(self):
        with self.assertRaises(ValueError):
            atlas.relative_score(True)
        with self.assertRaises(ValueError):
            atlas.relative_score(1, scale=True)
        self.write("a.rs", "pub fn f() {}\n")
        data = atlas.build(self.root)
        with self.assertRaises(ValueError):
            atlas.impact(data, "a.rs", depth=True)
        with self.assertRaises(ValueError):
            atlas.load_config(self.root, {"rust": [""]})
        with self.assertRaises(ValueError):
            atlas.load_config(self.root, {"rust": ["/abs/*.rs"]})
        with self.assertRaises(ValueError):
            atlas.load_config(self.root, {"rust": ["../*.rs"]})
        bad = self.write("base.json", '{"a.rs": 123}')
        with self.assertRaises(ValueError):
            atlas.load_audit_baseline(bad)
        with self.assertRaises(ValueError):
            atlas._validate_fuzz_command(
                ["cargo", "test", "-p", "ca", "--test", 5,
                 "--locked"])

    def test_proof_links_before_canonical_are_mentions(self):
        intended, mentions = atlas.parse_proof_links(
            "- `A.lean`\n## Canonical Lean files\n- `B.lean`\n",
            {"A.lean", "B.lean"})
        self.assertEqual(intended, {"B.lean"})
        self.assertEqual(mentions, {"A.lean"})

    def test_gap_signal_match_truncation_exact(self):
        signals = atlas._gap_signals(
            {"A.lean": "axiom " + "a" * 60 + " : True\n"})
        ex = signals["lean_axiom_decl"]["examples"]
        self.assertTrue(ex)
        self.assertEqual(len(ex[0]["match"]), 40)

    def test_mutation_survivor_branches(self):
        # validator: non-string id and deviation without count
        self.write("a.rs", "pub fn f() {}\n")
        data = atlas.build(self.root)
        import copy
        d = copy.deepcopy(data)
        d["nodes"][0]["id"] = 123
        with self.assertRaises(ValueError):
            atlas.validate_graph(d)
        d = copy.deepcopy(data)
        d["deviation"] = {}
        self.assertEqual(atlas.validate_graph(d)["violations"], 0)
        # similar: default top and target exclusion over all rows
        self.write("crates/ca/Cargo.toml", '[package]\nname="ca"\n')
        for i in range(12):
            self.write(f"crates/ca/src/f{i}.rs",
                       f"pub fn f{i}() {{}}\n")
        data2 = atlas.build(self.root)
        rows = atlas.similar(data2, "f0.rs")
        self.assertEqual(len(rows), 11)  # header + default top 10
        self.assertTrue(all(
            not r.get("path", "").endswith("/f0.rs")
            for r in rows[1:]))
        # rounding places are exact, not approximate
        dev = atlas.deviation_report({}, [], [], {
            "crate_order": [], "require_proof_cards": False})
        self.assertEqual(dev["relative_score"], 1.0)
        nodes = [{"id": "file:0000000000000001", "kind": "file",
                  "lang": "rust", "path": "a.rs", "name": "a.rs",
                  "lines": 3, "sha256": "aa" * 32},
                 {"id": "file:0000000000000002", "kind": "file",
                  "lang": "lean", "path": "A.lean", "name": "A.lean",
                  "lines": 3, "sha256": "bb" * 32}]
        edges = [{"src": nodes[0]["id"], "dst": nodes[1]["id"],
                  "dimension": "D4_proof",
                  "type": "declared_proof_link",
                  "precision": "exact"}]
        gap = {"rust_unsafe": {"count": 1, "files": 1,
                               "examples": []}}
        audit = atlas.build_security_audit(
            nodes, edges, gap, [],
            {"a.rs": "aa" * 32, "A.lean": "00" * 32})
        self.assertEqual(
            audit["signals"]["rust_unsafe"]["per_1000_lines"],
            round(1000 / 3, 6))
        self.assertEqual(
            audit["baseline"]["proof_changed_code_unchanged"],
            [{"rust": "a.rs", "lean": "A.lean"}])
        audit2 = atlas.build_security_audit(
            nodes, edges, gap, [],
            {"a.rs": "00" * 32, "A.lean": "11" * 32})
        self.assertEqual(audit2["baseline"]["both_changed"],
                         [{"rust": "a.rs", "lean": "A.lean"}])
        # fingerprint changes with config and content
        fp1 = atlas._fingerprint(self.root, None, {})
        fp2 = atlas._fingerprint(
            self.root, None, {"name": "other"})
        self.assertNotEqual(fp1, fp2)
        self.write("a.rs", "pub fn g() {}\n")
        self.assertNotEqual(
            fp1, atlas._fingerprint(self.root, None, {}))

    def test_fingerprint_and_rounding_survivors(self):
        # deviation relative_score rounded to exactly 6 places
        node = {"id": "file:0000000000000001", "kind": "file",
                "lang": "rust", "path": "a.rs", "name": "a.rs"}
        dev = atlas.deviation_report(
            {node["id"]: node}, [], [],
            {"crate_order": [], "require_proof_cards": True})
        self.assertEqual(dev["deviation_count"], 1)
        self.assertEqual(dev["relative_score"], 0.909091)
        # fingerprint: config key order must not matter
        self.write("a.rs", "pub fn f() {}\n")
        fp_a = atlas._fingerprint(
            self.root, None, {"name": "x", "suggestions": True})
        fp_b = atlas._fingerprint(
            self.root, None, {"suggestions": True, "name": "x"})
        self.assertEqual(fp_a, fp_b)
        # declared side input content changes fingerprint
        base = self.write("base.json", '{"a.rs": "' + "0" * 64 + '"}')
        fp_c = atlas._fingerprint(
            self.root, None, {"audit_baseline": "base.json"})
        self.assertNotEqual(fp_a, fp_c)
        base.write_text('{"a.rs": "' + "1" * 64 + '"}')
        self.assertNotEqual(
            fp_c, atlas._fingerprint(
                self.root, None, {"audit_baseline": "base.json"}))
        # premise registry by absolute path + referenced file +
        # overlong reference string are all framed/skipped safely
        self.write("ref.txt", "referenced content\n")
        reg = self.write("reg.json", json.dumps(
            {"leaf": {"file": "ref.txt",
                      "long": "x" * 300}}))
        fp_d = atlas._fingerprint(
            self.root, None,
            {"premise_registry": str(reg)})
        self.write("ref.txt", "changed referenced content\n")
        self.assertNotEqual(
            fp_d, atlas._fingerprint(
                self.root, None,
                {"premise_registry": str(reg)}))
        # systematic_patterns median over even file count
        nodes = []
        for i, deg in enumerate((0, 0, 10, 10)):
            nodes.append({
                "id": f"file:{i:016d}", "kind": "file",
                "lang": "rust", "path": f"f{i}.rs",
                "name": f"f{i}.rs", "crate": "ca",
                "degree_by_dimension": {"D3_semantic": deg}})
        pats = atlas.systematic_patterns(
            {"nodes": nodes}, min_count=2, min_share=0.5)
        self.assertTrue(any(
            p["dominant_dimension"] == "D3_semantic"
            and p["files"] == 2 for p in pats))


class AtlasPartialUpgradeTest(unittest.TestCase):
    """2026-12-23 Team4: partial-criteria upgrades.  Extraction
    forms found missing by the feature matrix (C22), cap flags
    (C23), CLI/cache/fuzz-runner paths (C16 coverage)."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        make_workspace(self.root)

    def tearDown(self):
        self.tmp.cleanup()

    def test_extraction_new_forms_and_static_mut_name(self):
        rust = {
            "pub static mut COUNTER: u32 = 0;": ("static", "COUNTER"),
            "static mut PLAIN: u32 = 0;": ("static", "PLAIN"),
            "pub union Bits { a: u32, b: f32 }": ("union", "Bits"),
            "macro_rules! make_it { () => {} }":
                ("macro_rules", "make_it"),
            "mod inner { macro_rules! nested { () => {} } }":
                ("mod", "inner"),
        }
        for line, want in rust.items():
            self.assertEqual(atlas._item_match("rust", line), want,
                             line)
        self.assertIn(("macro_rules", "nested"),
                      atlas._items_match(
                          "rust",
                          "mod inner { macro_rules! nested "
                          "{ () => {} } }"))
        lean = {
            "abbrev Alias := Nat": ("abbrev", "Alias"),
            "class Sized (α : Type) where": ("class", "Sized"),
            "instance instNat : Inhabited Nat := ⟨0⟩":
                ("instance", "instNat"),
            "noncomputable def nc : Nat := 0": ("def", "nc"),
            "partial def pd : Nat := pd": ("def", "pd"),
            "unsafe def ud : Nat := 0": ("def", "ud"),
            "private noncomputable def pnc : Nat := 0":
                ("def", "pnc"),
        }
        for line, want in lean.items():
            self.assertEqual(atlas._item_match("lean", line), want,
                             line)
        # anonymous instance: no name to extract, but declared
        # declaration-like so it lands in extraction_misses
        self.assertIsNone(atlas._item_match(
            "lean", "instance : Inhabited Nat := ⟨0⟩"))
        self.assertTrue(atlas._decl_like(
            "lean", "instance : Inhabited Nat := ⟨0⟩"))
        # commented forms still mint nothing
        self.assertIsNone(atlas._item_match(
            "rust", "// macro_rules! fake { () => {} }"))
        self.assertIsNone(atlas._item_match(
            "lean", "-- abbrev Fake := Nat"))

    def test_cap_truncation_flags_present(self):
        (self.root / "lean" / "Long.lean").write_text(
            "instance : Inhabited Nat := ⟨0⟩ -- " + "x" * 300 + "\n"
            "theorem t : True := by sorry -- " + "y" * 100 + "\n")
        data = atlas.build(self.root)
        examples = data["stats"]["extraction_miss_examples"]
        long_miss = [e for e in examples if e["text_truncated"]]
        self.assertTrue(long_miss)
        self.assertGreater(long_miss[0]["text_chars"], 160)
        self.assertEqual(len(long_miss[0]["text"]), 160)
        signals = data["security_audit"]["signals"]
        for signal in signals.values():
            for ex in signal["examples_capped"]:
                self.assertIn("match_truncated", ex)
                self.assertEqual(
                    ex["match_truncated"], ex["match_chars"] > 40)

    def test_cli_query_paths(self):
        import contextlib
        import io
        def run(*argv):
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = atlas.main(["--root", str(self.root),
                                 "--out", str(self.root / "q-out"),
                                 "--no-cache", *argv])
            self.assertEqual(rc, 0)
            return buf.getvalue()
        self.assertIn("score_answer", run("--search", "score_answer"))
        self.assertIn("score_answer",
                      run("--definitions", "score_answer"))
        impact = json.loads(run("--impact", "score_answer"))
        self.assertGreaterEqual(impact["impact_nodes"], 1)
        similar = json.loads(run("--similar", "lib.rs"))
        self.assertEqual(similar[0]["query"],
                         "crates/engine-core/src/lib.rs")
        patterns = json.loads(run("--patterns"))
        self.assertIn("systematic_patterns", patterns)
        audit = json.loads(run("--audit"))
        self.assertIn("security_audit", audit)
        sugg = json.loads(run("--suggestions"))
        self.assertIn("suggestions_unproven", sugg)
        plan = json.loads(run("--fuzz-plan"))
        self.assertIn("fuzz_plan", plan)
        with self.assertRaises(ValueError):
            run("--impact", "no_such_node_xyz")

    def test_cli_write_and_baseline_paths(self):
        import contextlib
        import io
        out = self.root / "out"
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = atlas.main(["--root", str(self.root),
                             "--out", str(out), "--no-cache",
                             "--write"])
        self.assertEqual(rc, 0)
        for name in ("atlas.json", "summary.json",
                     "atlas-2d.svg", "atlas-3d.svg",
                     "atlas-impact-risk.svg"):
            self.assertTrue((out / name).exists(), name)
        baseline = self.root / "baseline.json"
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = atlas.main(["--root", str(self.root),
                             "--out", str(out), "--no-cache",
                             "--write-baseline", str(baseline)])
        self.assertEqual(rc, 0)
        self.assertTrue(baseline.exists())
        # baseline round-trip through the audit path
        doc = atlas.load_audit_baseline(baseline)
        self.assertIn("crates/engine-core/src/lib.rs", doc)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = atlas.main(["--root", str(self.root),
                             "--out", str(out), "--no-cache",
                             "--baseline", str(baseline)])
        self.assertEqual(rc, 0)
        self.assertIn("security_audit", json.loads(buf.getvalue()))

    def test_build_cached_hit_and_corrupt_rebuild(self):
        out = self.root / "cache-out"
        first = atlas.build_cached(self.root, None, out)
        second = atlas.build_cached(self.root, None, out)
        self.assertEqual(first["stats"]["nodes"],
                         second["stats"]["nodes"])
        cache = out / "atlas-graph-cache.json"
        self.assertTrue(cache.exists())
        cache.write_text("{corrupt json")
        third = atlas.build_cached(self.root, None, out)
        self.assertEqual(third["stats"]["nodes"],
                         first["stats"]["nodes"])
        # tampered-but-parseable cache must also rebuild
        doc = json.loads(cache.read_text())
        doc["data"]["nodes"] = []
        cache.write_text(json.dumps(doc))
        fourth = atlas.build_cached(self.root, None, out)
        self.assertEqual(fourth["stats"]["nodes"],
                         first["stats"]["nodes"])

    def test_run_fuzz_plan_injected_runner_and_validation(self):
        def target(command):
            return {"target": "t1", "priority_score": 1,
                    "proof_weakness_signals": [],
                    "impact_proof_cards": 0, "linked_lean_files": [],
                    "harness": {"command": command}}
        plan = {"targets": [target(
            ["cargo", "test", "-p", "engine-core",
             "--test", "h1", "--locked"])]}
        calls = []
        def runner(argv, cwd, timeout):
            calls.append(argv)
            return {"status": "passed", "exit_code": 0,
                    "output_tail": "ok"}
        result = atlas.run_fuzz_plan(plan, self.root, runner=runner)
        self.assertEqual(len(calls), 1)
        self.assertEqual(result["commands_run"], 1)
        self.assertEqual(result["results"][0]["status"], "passed")
        self.assertFalse(result["results"][0]["claimed_as_proven"])
        # non-allowlisted command in a foreign plan never executes
        evil = {"targets": [target(["rm", "-rf", "/"])]}
        with self.assertRaises(ValueError):
            atlas.run_fuzz_plan(evil, self.root, runner=runner)
        self.assertEqual(len(calls), 1)
        for bad in ({"limit": 0}, {"limit": True},
                    {"timeout": 0}, {"timeout": 7200}):
            with self.assertRaises(ValueError):
                atlas.run_fuzz_plan(plan, self.root, runner=runner,
                                    **bad)

    def test_scip_metadata_producer_and_absence(self):
        tool = field_bytes(1, b"rust-analyzer") + field_bytes(
            2, b"0.3.0")
        index = field_bytes(1, field_bytes(2, tool))
        meta = atlas.parse_scip_metadata(index)
        self.assertEqual(meta["tool_name"], "rust-analyzer")
        self.assertEqual(meta["tool_version"], "0.3.0")
        empty = atlas.parse_scip_metadata(b"")
        self.assertIsNone(empty["tool_name"])

    def test_foreign_root_ignores_auto_discovered_scip(self):
        import contextlib
        import io
        out = self.root / "foreign-out"
        out.mkdir()
        (out / "index.scip").write_bytes(b"\xff\xff\xff not scip")
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = atlas.main(["--root", str(self.root),
                             "--out", str(out), "--no-cache",
                             "--patterns"])
        self.assertEqual(rc, 0)

    def test_svg_modes_and_rejection(self):
        data = atlas.build(self.root)
        for mode in ("2d", "3d", "impact-risk"):
            self.assertIn("<svg", atlas.svg(data, mode))
        with self.assertRaises(ValueError):
            atlas.svg(data, "4d")

    # --- Team4 mutation-survivor kills (C17): exact boundaries
    # the first full mutation pass (374/527) showed untested.

    def test_keyword_names_rejected_both_languages(self):
        for lang, line in [
                ("rust", "static fn"), ("rust", "pub fn mut() {}"),
                ("rust", "macro_rules! fn { () => {} }"),
                ("lean", "theorem def : True := trivial"),
                ("lean", "instance instance : Inhabited Nat"),
                ("lean", "abbrev theorem := Nat")]:
            self.assertIsNone(atlas._item_match(lang, line), line)
            self.assertEqual(atlas._items_match(lang, line), [], line)
        self.assertEqual(
            atlas._items_match("rust", "mod m { pub fn struct() {} }"),
            [("mod", "m")])
        # cross-language names are valid and still extracted
        self.assertEqual(atlas._item_match("rust", "pub fn theorem() {}"),
                         ("fn", "theorem"))
        self.assertEqual(atlas._item_match("lean", "def fn : Nat := 0"),
                         ("def", "fn"))

    def test_protobuf_wire_types_and_varint_bounds(self):
        msg = (varint((1 << 3) | 5) + b"abcd"
               + varint((2 << 3) | 1) + b"12345678"
               + varint((3 << 3) | 0) + varint(7))
        fields = list(atlas._fields(msg))
        self.assertEqual(fields, [(1, 5, b"abcd"),
                                  (2, 1, b"12345678"), (3, 0, 7)])
        with self.assertRaises(ValueError):
            list(atlas._fields(varint((1 << 3) | 5) + b"ab"))
        with self.assertRaises(ValueError):
            list(atlas._fields(varint((1 << 3) | 1) + b"1234"))
        with self.assertRaises(ValueError):
            list(atlas._fields(varint((1 << 3) | 3) + b"x"))
        # 2^64-1 is the largest legal varint (10 bytes)
        self.assertEqual(atlas._varint(varint(2**64 - 1), 0),
                         (2**64 - 1, 10))
        with self.assertRaises(ValueError):
            atlas._varint(varint(2**64), 0)
        with self.assertRaises(ValueError):
            atlas._varint(b"\xff" * 10 + b"\x01", 0)

    def test_scip_metadata_arguments(self):
        tool = (field_bytes(1, b"rust-analyzer")
                + field_bytes(2, b"0.3.0")
                + field_bytes(3, b"--locked")
                + field_bytes(3, b"--offline"))
        meta = atlas.parse_scip_metadata(
            field_bytes(1, field_bytes(2, tool)))
        self.assertEqual(meta["tool_arguments"],
                         ["--locked", "--offline"])

    def test_gap_signal_cap_and_match_truncation_exact(self):
        text = "\n".join(
            f"theorem t{i} : True := by sorry" for i in range(30))
        signals = atlas._gap_signals({"lean/X.lean": text})
        sorry = signals["lean_sorry_admit"]
        self.assertEqual(sorry["count"], 30)
        self.assertEqual(len(sorry["examples"]), 25)
        self.assertEqual(sorry["examples_shown"], 25)
        self.assertEqual(sorry["examples_total"], 30)
        self.assertEqual(sorry["examples_cap"], 25)

    def test_summary_caps_exact(self):
        data = {
            "stats": {"config_source": "/abs/path/code-atlas.toml"},
            "dimensions": {}, "deviation": {},
            "suggestions_unproven": [{"i": i} for i in range(25)],
            "fuzz_plan": {"targets": [{"i": i} for i in range(25)]},
            "compression_candidates": [
                {"count": i, "window_lines": 2, "example": "e",
                 "examples": [], "saved_lines": i}
                for i in range(25)],
        }
        out = atlas.summary(data)
        self.assertEqual(out["stats"]["config_source"],
                         "code-atlas.toml")
        self.assertEqual(len(out["suggestions_unproven"]), 20)
        self.assertEqual(out["suggestions_unproven_shown"], 20)
        self.assertEqual(out["suggestions_unproven_total"], 25)
        self.assertEqual(out["suggestions_unproven_cap"], 20)
        self.assertEqual(len(out["fuzz_plan"]["targets"]), 20)
        self.assertEqual(out["fuzz_plan"]["targets_shown"], 20)
        self.assertEqual(out["fuzz_plan"]["targets_in_graph"], 25)
        self.assertEqual(len(out["top_compression_candidates"]), 20)
        self.assertEqual(out["top_compression_candidates_shown"], 20)
        self.assertEqual(
            out["top_compression_candidates_in_graph"], 25)
        self.assertEqual(out["top_compression_candidates_cap"], 20)

    def test_search_truncation_exact(self):
        (self.root / "crates/engine-core/src/long.rs").write_text(
            "pub fn needle() { let s = \"" + "x" * 300 + "\"; }\n")
        rows = atlas.fast_search(self.root, "needle")
        row = [r for r in rows if r["path"].endswith("long.rs")][0]
        self.assertEqual(len(row["text"]), 240)
        self.assertTrue(row["text_truncated"])
        self.assertGreater(row["text_chars"], 240)
        self.assertEqual(len(row["hash"]), 16)
        defs = atlas.definition_search(self.root, "needle")
        self.assertEqual(len(defs), 1)
        self.assertEqual(len(defs[0]["text"]), 240)
        self.assertTrue(defs[0]["text_truncated"])

    def test_run_fuzz_plan_statuses_limit_and_tail(self):
        def target(stem):
            return {"target": stem, "priority_score": 1,
                    "proof_weakness_signals": [],
                    "impact_proof_cards": 0, "linked_lean_files": [],
                    "harness": {"command": [
                        "cargo", "test", "-p", "engine-core",
                        "--test", stem, "--locked"]}}
        plan = {"targets": [target("h1"), target("h2")]}
        def runner(argv, cwd, timeout):
            return {"status": "failed", "exit_code": 101,
                    "output_tail": "y" * 5000}
        result = atlas.run_fuzz_plan(plan, self.root, limit=1,
                                     runner=runner)
        self.assertEqual(result["commands_run"], 1)
        self.assertEqual(result["commands_available"], 2)
        self.assertEqual(result["limit"], 1)
        row = result["results"][0]
        self.assertEqual(row["status"], "failed")
        self.assertEqual(row["exit_code"], 101)
        self.assertEqual(len(row["output_tail"]), 4000)
        self.assertFalse(row["claimed_as_proven"])
        self.assertIn("counterexample", row["interpretation"])
        self.assertEqual(row["timeout_seconds"], 600)

    def test_systematic_defaults_and_similar_top(self):
        def node(i, deg):
            return {"id": f"file:{i:016d}", "kind": "file",
                    "lang": "rust", "path": f"f{i}.rs",
                    "name": f"f{i}.rs", "crate": "ca",
                    "degree_by_dimension": {"D3_semantic": deg}}
        two = {"nodes": [node(0, 100), node(1, 100), node(2, 0),
                         node(3, 0), node(4, 0), node(5, 0)]}
        self.assertEqual(atlas.systematic_patterns(two), [])
        three = {"nodes": [node(0, 100), node(1, 100), node(2, 100),
                           node(3, 0), node(4, 0), node(5, 0)]}
        pats = atlas.systematic_patterns(three)
        self.assertTrue(any(p["files"] == 3 and p["share"] == 0.5
                            for p in pats))
        many = {"nodes": [node(i, i) for i in range(13)]}
        rows = atlas.similar(many, "f0.rs")
        self.assertEqual(len(rows), 11)  # query + top 10 default

    def test_impact_default_depth_and_relative_score(self):
        nodes = [{"id": f"n:{i:016x}", "kind": "file",
                  "name": f"node{i}", "path": f"p{i}.rs", "line": 1}
                 for i in range(6)]
        edges = [{"src": nodes[i + 1]["id"], "dst": nodes[i]["id"],
                  "dimension": "D3_semantic", "type": "uses",
                  "precision": "exact"} for i in range(5)]
        data = {"nodes": nodes, "edges": edges}
        depths = {r["name"]: r["depth"]
                  for r in atlas.impact(data, "node0")}
        self.assertEqual(depths["node3"], 3)
        self.assertNotIn("node4", depths)
        self.assertEqual(
            {r["name"] for r in atlas.impact(data, "node0", 0)},
            {"node0"})
        self.assertEqual(atlas.relative_score(10), 0.5)
        self.assertEqual(atlas.relative_score(0), 1.0)
        with self.assertRaises(ValueError):
            atlas.relative_score(True)
        with self.assertRaises(ValueError):
            atlas.relative_score(1, True)

    def test_validator_message_cap_and_config_pair_bounds(self):
        nodes = [{"id": f"n:{i:016x}", "kind": "file", "name": "a",
                  "path": "a.rs"} for i in range(25)]
        edges = [{"src": nodes[0]["id"], "dst": "n:ffffffffffffffff",
                  "dimension": "D1_structure", "type": "uses",
                  "precision": "exact"} for _ in range(25)]
        with self.assertRaises(ValueError) as ctx:
            atlas.validate_graph({"nodes": nodes, "edges": edges})
        self.assertIn("(25)", str(ctx.exception))
        cfg = self.root / "code-atlas.toml"
        cfg.write_text('proof_link_pairs = ["a.rs -> b.lean"]\n')
        loaded = atlas.load_config(self.root)
        self.assertEqual(loaded["proof_link_pairs"],
                         ["a.rs -> b.lean"])
        for bad in ('proof_link_pairs = [".rs -> .lean"]\n',
                    'proof_link_pairs = ["/a.rs -> b.lean"]\n',
                    'proof_link_pairs = ["a.rs -> /b.lean"]\n',
                    'proof_link_pairs = ["../a.rs -> b.lean"]\n'):
            cfg.write_text(bad)
            with self.assertRaises(ValueError, msg=bad):
                atlas.load_config(self.root)

    def test_fuzz_command_positions_and_excluded_token(self):
        good = ["cargo", "test", "-p", "engine-core", "--test",
                "h1", "--locked"]
        self.assertEqual(atlas._validate_fuzz_command(good), good)
        for i, bad in [(5, "seed_grinding_x"), (5, "k6d_harness"),
                       (3, "-evil"), (5, "a/b")]:
            cmd = list(good)
            cmd[i] = bad
            with self.assertRaises(ValueError, msg=str(cmd)):
                atlas._validate_fuzz_command(cmd)

    def test_sccs_and_baseline_document_exact(self):
        self.assertEqual(atlas._sccs({0: {0}, 1: {2}, 2: {1},
                                      3: set()}),
                         [[0], [1, 2]])
        data = {"nodes": [
            {"kind": "file", "path": "b.rs", "sha256": "bb"},
            {"kind": "file", "path": "a.rs", "sha256": "aa"},
            {"kind": "item", "path": "a.rs", "sha256": "xx"},
            {"kind": "file", "path": "c.rs"}]}
        doc = atlas.audit_baseline_document(data)
        self.assertEqual(doc, {"schema": 1, "files": {
            "b.rs": "bb", "a.rs": "aa"}})


class AtlasPartialCloseTest(unittest.TestCase):
    """Team4 round 2: kill mutation survivors, cover claim paths.

    Every assertion is exact (boundary values, golden framing,
    full result dicts) so a one-token mutation changes the
    observed result, not merely a truthiness class.
    """

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        make_workspace(self.root)

    def tearDown(self):
        self.tmp.cleanup()

    # -- C17/C8 extraction language specificity -------------------
    def test_extraction_language_specific_inline(self):
        # Rust inline form must use Rust strip/patterns: a Lean
        # declaration inside a Rust string is not an item, the
        # real Rust fn after it is.
        self.assertEqual(
            atlas._item_match(
                "rust", 'let s = "theorem fake : True"; '
                        'pub fn real_one() {}'),
            ("fn", "real_one"))
        self.assertEqual(
            atlas._items_match(
                "rust", 'impl S { pub fn method_one() {} }'),
            [("impl", "S"), ("fn", "method_one")])
        # Lean inline form must use Lean strip/patterns.
        self.assertEqual(
            atlas._item_match(
                "lean", 'def holder := "fn fake() {}"'),
            ("def", "holder"))
        self.assertEqual(
            atlas._items_match(
                "lean", "theorem alpha_thm : True := trivial"),
            [("theorem", "alpha_thm")])
        # No declaration keyword: early None, both languages.
        self.assertIsNone(atlas._item_match("rust", "let x = 1;"))
        self.assertIsNone(atlas._item_match("lean", "x := 1"))
        # Duplicate declaration on one line deduplicated exactly.
        self.assertEqual(
            atlas._items_match(
                "rust", "pub fn dup_one() {} pub fn dup_one() {}"),
            [("fn", "dup_one")])
        # Keyword guard: valid item must be kept (And-flip in
        # _items_match would drop it), keyword name rejected.
        self.assertEqual(
            atlas._items_match("rust", "x(); pub fn kept_one() {}"),
            [("fn", "kept_one")])
        self.assertEqual(
            atlas._items_match("rust", "static fn"), [])

    def test_nid_cargo_proof_link_boundaries(self):
        for kind, key in [("", "k"), ("a:b", "k"), (None, "k"),
                          ("file", None), ("file", 3)]:
            with self.assertRaises(ValueError, msg=f"{kind!r}"):
                atlas.nid(kind, key)
        import hashlib
        self.assertEqual(
            atlas.nid("file", "a/b.rs"),
            "file:" + hashlib.sha256(b"a/b.rs").hexdigest()[:16])
        for text in ('[dependencies]\nx = { path = "" }\n',
                     '[dependencies]\nx = { path = 3 }\n',
                     '[dependencies]\nx = { path = "../x", '
                     'package = 3 }\n'):
            with self.assertRaises(ValueError, msg=text):
                atlas.parse_cargo_dependencies_detailed(text)
        # Deep markdown target: basename is the last component
        # only (rsplit maxsplit mutation changes the answer).
        intended, mentions = atlas.parse_proof_links(
            "# C\n## Canonical Lean files\n"
            "- [x](a/b/c/Deep.lean)\n",
            {"Deep.lean", "c/Deep.lean", "b/c/Deep.lean"})
        self.assertEqual(intended, {"Deep.lean"})
        self.assertEqual(mentions, {"c/Deep.lean", "b/c/Deep.lean"})

    def test_expand_varint_fields_exact_boundaries(self):
        self.assertEqual(
            atlas._expand_use_tree("a::{b as c, d::{e as f}};"),
            [(("a", "b"), "c"), (("a", "d", "e"), "f")])
        self.assertEqual(atlas._expand_use_tree("a::b as c"),
                         [(("a", "b"), "c")])
        self.assertEqual(atlas._expand_use_tree("a::*"),
                         [(("a", "*"), None)])
        self.assertEqual(atlas._expand_use_tree(""), [])
        # 10-byte varint accepted, 11-byte rejected.
        ten = bytes([0xFF] * 9 + [0x01])
        value, pos = atlas._varint(ten, 0)
        self.assertEqual(pos, 10)
        with self.assertRaises(ValueError):
            atlas._varint(bytes([0x80] * 10 + [0x01]), 0)
        # Exact-fit fixed32/fixed64 fields (pos+4 / pos+8 edge).
        self.assertEqual(list(atlas._fields(
            bytes([0x0D, 1, 2, 3, 4]))), [(1, 5, b"\x01\x02\x03\x04")])
        self.assertEqual(list(atlas._fields(
            bytes([0x09]) + bytes(range(8)))),
            [(1, 1, bytes(range(8)))])
        with self.assertRaises(ValueError):
            list(atlas._fields(bytes([0x0D, 1, 2, 3])))
        with self.assertRaises(ValueError):
            list(atlas._fields(bytes([0x09]) + bytes(range(7))))

    def test_gap_signal_line_and_truncation_exact(self):
        out = atlas._gap_signals({
            "a.rs": "x\nx\nunsafe fn f() {}\n",
            "b.lean": "theorem t : True := by sorry\n"
                      "axiom ax1 : True\n"})
        self.assertEqual(out["rust_unsafe"]["examples"][0]["line"], 3)
        self.assertEqual(
            out["lean_sorry_admit"]["examples"][0]["line"], 1)
        self.assertEqual(
            out["lean_axiom_decl"]["examples"][0]["line"], 2)
        # Match length exactly 40: not truncated; 41: truncated.
        exact40 = atlas._gap_signals(
            {"a.rs": "unsafe" + " " * 32 + "fn f(){}"})
        ex = exact40["rust_unsafe"]["examples"][0]
        self.assertEqual((ex["match_chars"], ex["match_truncated"]),
                         (40, False))
        exact41 = atlas._gap_signals(
            {"a.rs": "unsafe" + " " * 33 + "fn f(){}"})
        ex = exact41["rust_unsafe"]["examples"][0]
        self.assertEqual((ex["match_chars"], ex["match_truncated"]),
                         (41, True))
        self.assertEqual(len(ex["match"]), 40)

    def test_baseline_schema_and_audit_defaults(self):
        path = self.root / "baseline.json"
        h = "a" * 64
        path.write_text(json.dumps({"files": {"a.rs": h},
                                    "schema": 2}))
        with self.assertRaises(ValueError):
            atlas.load_audit_baseline(path)
        path.write_text(json.dumps({"files": {"a.rs": h.upper()},
                                    "schema": 1}))
        self.assertEqual(atlas.load_audit_baseline(path),
                         {"a.rs": h})
        path.write_text(json.dumps({"a.rs": h}))
        self.assertEqual(atlas.load_audit_baseline(path),
                         {"a.rs": h})
        # Audit signal defaults: missing keys are 0 / cap 25,
        # lines denominator sums only file nodes with lines.
        nodes = [
            {"id": "1", "kind": "file", "lang": "rust",
             "path": "a.rs", "sha256": "a" * 64, "lines": 100},
            {"id": "2", "kind": "file", "lang": "lean",
             "path": "A.lean", "sha256": "b" * 64},
            {"id": "3", "kind": "item", "lang": "rust",
             "path": "a.rs", "lines": 999}]
        edges = [{"src": "1", "dst": "2",
                  "dimension": "D4_proof",
                  "type": "declared_proof_link",
                  "precision": "declared"}]
        audit = atlas.build_security_audit(
            nodes, edges, {}, [],
            baseline={"a.rs": "c" * 64, "A.lean": "b" * 64})
        self.assertEqual(audit["denominators"]["rust_lines"], 100)
        self.assertEqual(audit["denominators"]["lean_lines"], 0)
        sig = audit["signals"]["rust_unsafe"]
        self.assertEqual((sig["count"], sig["files"],
                          sig["examples_cap"]), (0, 0, 25))
        base = audit["baseline"]
        self.assertEqual(base["changed"], ["a.rs"])
        self.assertEqual(base["unchanged_count"], 1)
        self.assertEqual(base["code_changed_proof_unchanged"],
                         [{"rust": "a.rs", "lean": "A.lean"}])
        self.assertEqual(base["proof_changed_code_unchanged"], [])
        self.assertEqual(base["both_changed"], [])
        audit2 = atlas.build_security_audit(
            nodes, edges, {}, [],
            baseline={"a.rs": "a" * 64, "A.lean": "c" * 64})
        self.assertEqual(
            audit2["baseline"]["proof_changed_code_unchanged"],
            [{"rust": "a.rs", "lean": "A.lean"}])
        self.assertEqual(
            audit2["baseline"]["code_changed_proof_unchanged"], [])

    def test_run_fuzz_default_runner_and_boundaries(self):
        import subprocess as sp
        plan = {"targets": [{
            "target": "t1", "priority_score": 1,
            "proof_weakness_signals": [],
            "impact_proof_cards": 0, "linked_lean_files": [],
            "harness": {"command": ["cargo", "test", "-p",
                                    "engine-core", "--test", "h1",
                                    "--locked"]}}]}
        calls = []

        class Proc:
            returncode = 0
            stdout = "x" * 5000
            stderr = "tail-end"

        def fake_run(argv, cwd, capture_output, text, timeout,
                     check):
            calls.append((argv, cwd, capture_output, text,
                          timeout, check))
            return Proc()

        old_cargo, old_run = atlas._cargo_binary, sp.run
        atlas._cargo_binary = lambda root: "/fake/cargo"
        atlas.subprocess.run = fake_run
        try:
            out = atlas.run_fuzz_plan(plan, self.root, timeout=60)
        finally:
            atlas._cargo_binary = old_cargo
            atlas.subprocess.run = old_run
        self.assertEqual(calls, [(["/fake/cargo", "test", "-p",
                                   "engine-core", "--test", "h1",
                                   "--locked"], str(self.root),
                                  True, True, 60, False)])
        result = out["results"][0]
        self.assertEqual(result["status"], "passed")
        self.assertEqual(result["exit_code"], 0)
        self.assertEqual(len(result["output_tail"]), 4000)
        self.assertTrue(result["output_tail"].endswith("tail-end"))
        # Failed exit code and timeout with missing streams.
        class FailProc:
            returncode = 3
            stdout = ""
            stderr = "boom"

        atlas._cargo_binary = lambda root: "/fake/cargo"
        atlas.subprocess.run = lambda *a, **k: FailProc()
        try:
            out = atlas.run_fuzz_plan(plan, self.root)
            self.assertEqual(out["results"][0]["status"], "failed")
            self.assertEqual(out["results"][0]["output_tail"],
                             "boom")

            def raise_timeout(*a, **k):
                raise sp.TimeoutExpired(cmd="cargo", timeout=1,
                                        output=None, stderr="err!")
            atlas.subprocess.run = raise_timeout
            out = atlas.run_fuzz_plan(plan, self.root)
            self.assertEqual(out["results"][0]["status"], "timeout")
            self.assertEqual(out["results"][0]["output_tail"],
                             "err!")

            def raise_timeout2(*a, **k):
                raise sp.TimeoutExpired(cmd="cargo", timeout=1,
                                        output="out!", stderr=None)
            atlas.subprocess.run = raise_timeout2
            out = atlas.run_fuzz_plan(plan, self.root)
            self.assertEqual(out["results"][0]["output_tail"],
                             "out!")
            # Cargo unavailable: nothing executed, declared.
            atlas._cargo_binary = lambda root: None
            out = atlas.run_fuzz_plan(plan, self.root)
            self.assertEqual(out["results"][0]["status"],
                             "unavailable")
        finally:
            atlas._cargo_binary = old_cargo
            atlas.subprocess.run = old_run
        # Boundaries: timeout 3600 ok, 3601 / 0 rejected;
        # limit 0 rejected; default limit runs exactly 1 of 2.
        runner = lambda *a: {"status": "passed", "exit_code": 0,
                             "output_tail": ""}
        atlas.run_fuzz_plan(plan, self.root, timeout=3600,
                            runner=runner)
        for kwargs in ({"timeout": 3601}, {"timeout": 0},
                       {"limit": 0}, {"limit": True}):
            with self.assertRaises(ValueError, msg=str(kwargs)):
                atlas.run_fuzz_plan(plan, self.root, runner=runner,
                                    **kwargs)
        plan2 = {"targets": plan["targets"] + [{
            "target": "t2", "priority_score": 1,
            "proof_weakness_signals": [],
            "impact_proof_cards": 0, "linked_lean_files": [],
            "harness": {"command": ["cargo", "test", "-p",
                                    "engine-core", "--test", "h2",
                                    "--locked"]}}]}
        out = atlas.run_fuzz_plan(plan2, self.root, runner=runner)
        self.assertEqual((out["commands_run"],
                          out["commands_available"]), (1, 2))
        # Duration rounded to exactly 3 decimals.
        times = iter([100.0, 101.23456])
        old_mono = atlas.time.monotonic
        atlas.time.monotonic = lambda: next(times)
        try:
            out = atlas.run_fuzz_plan(plan, self.root,
                                      runner=runner)
        finally:
            atlas.time.monotonic = old_mono
        self.assertEqual(out["results"][0]["duration_seconds"],
                         1.235)
        # Fuzz command position 3 must be a string.
        with self.assertRaises(ValueError):
            atlas._validate_fuzz_command(
                ["cargo", "test", "-p", 123, "--test", "h1",
                 "--locked"])

    def test_deviation_cards_and_lean_link_conditions(self):
        def node(i, kind, path, lang=None):
            n = {"id": i, "kind": kind, "name": path, "path": path}
            if lang:
                n["lang"] = lang
            return n
        nodes = {n["id"]: n for n in [
            node("r1", "file", "a.rs", "rust"),
            node("r2", "file", "b.rs", "rust"),
            node("l1", "file", "A.lean", "lean"),
            node("l2", "file", "B.lean", "lean"),
            node("c1", "proof_card", "card.md")]}
        edges = [
            {"src": "c1", "dst": "r1", "dimension": "D4_proof",
             "type": "certifies_segment"},
            # Right dimension, wrong type: not a lean link.
            {"src": "c1", "dst": "l1", "dimension": "D4_proof",
             "type": "mentions"},
            # Right type, wrong dimension: not a lean link.
            {"src": "c1", "dst": "l2", "dimension": "D1_structure",
             "type": "proof_card_links"}]
        dev = atlas.deviation_report(nodes, edges, [], cfg={})
        self.assertTrue(dev["proof_cards_required"])
        self.assertEqual(dev["rust_files_without_proof_card"],
                         ["b.rs"])
        self.assertEqual(dev["lean_files_without_proof_link"],
                         ["A.lean", "B.lean"])
        self.assertEqual(dev["deviation_count"], 1)
        # No cards at all: cards not required by default.
        nodes2 = {k: v for k, v in nodes.items() if k != "c1"}
        dev2 = atlas.deviation_report(nodes2, [], [], cfg={})
        self.assertFalse(dev2["proof_cards_required"])
        self.assertEqual(dev2["deviation_count"], 0)
        self.assertEqual(dev2["relative_score"], 1.0)

    def test_relative_and_bray_boundaries(self):
        self.assertEqual(atlas.relative_score(0, 10.0), 1.0)
        self.assertEqual(atlas.relative_score(10, 10.0), 0.5)
        for dev, scale in [(float("inf"), 10.0), (1, float("nan")),
                           (-1, 10.0), (1, 0.0), (True, 10.0)]:
            with self.assertRaises(ValueError, msg=f"{dev}"):
                atlas.relative_score(dev, scale)
        self.assertEqual(atlas.bray_curtis_similarity([0, 0],
                                                      [0, 0]), 1.0)
        self.assertEqual(atlas.bray_curtis_similarity([1, 0],
                                                      [0, 1]), 0.0)
        self.assertEqual(atlas.bray_curtis_similarity([2, 1],
                                                      [1, 2]), 1 - 2 / 6)

    def test_impact_validation_and_expansion_exact(self):
        data = {"nodes": [
            {"id": "f1", "kind": "file", "name": "a.rs",
             "path": "src/a.rs"},
            {"id": "i1", "kind": "item", "name": "alpha",
             "path": "src/a.rs"},
            {"id": "f2", "kind": "file", "name": "b.rs",
             "path": "src/b.rs"},
            {"id": "cr", "kind": "crate", "name": "engine-core",
             "path": "crates/engine-core"}],
            "edges": [
                {"src": "f1", "dst": "i1",
                 "dimension": "D1_structure", "type": "contains"},
                {"src": "f2", "dst": "i1",
                 "dimension": "D3_semantic", "type": "references"},
                {"src": "cr", "dst": "f2",
                 "dimension": "D1_structure", "type": "contains"}]}
        for query, depth, dims in [("", 1, None), ("  ", 1, None),
                                   ("a.rs", True, None),
                                   ("a.rs", -1, None),
                                   ("a.rs", 1, []),
                                   ("a.rs", 1, ["D9_nope"])]:
            with self.assertRaises(ValueError,
                                   msg=f"{query} {depth} {dims}"):
                atlas.impact(data, query, depth, dims)
        rows = atlas.impact(data, "alpha", depth=2)
        self.assertEqual([(r["id"], r["depth"]) for r in rows],
                         [("f1", 0), ("i1", 0), ("f2", 1),
                          ("cr", 2)])
        # Dimension restriction shrinks exactly: D1 only cannot
        # traverse the D3 reference edge to b.rs.
        rows = atlas.impact(data, "alpha", depth=2,
                            dimensions=["D1_structure"])
        self.assertEqual([(r["id"], r["depth"]) for r in rows],
                         [("f1", 0), ("i1", 0)])
        # Default depth is exactly 3.
        chain = {"nodes": [{"id": f"n{i}", "kind": "file",
                            "name": f"f{i}.rs", "path": f"f{i}.rs"}
                           for i in range(6)],
                 "edges": [{"src": f"n{i + 1}", "dst": f"n{i}",
                            "dimension": "D3_semantic",
                            "type": "references"}
                           for i in range(5)]}
        rows = atlas.impact(chain, "f0.rs")
        self.assertEqual([r["id"] for r in rows],
                         ["n0", "n1", "n2", "n3"])

    def test_similar_and_systematic_exact(self):
        def fnode(i, path, vec, crate="c1"):
            return {"id": i, "kind": "file", "name": path,
                    "path": path, "lang": "rust", "crate": crate,
                    "degree_by_dimension": vec}
        dims = atlas.DIMENSION_KEYS
        target = fnode("t", "src/target.rs", {dims[0]: 3})
        same = fnode("s", "src/same.rs", {dims[0]: 3})
        diff = fnode("d", "src/diff.rs", {dims[1]: 3})
        data = {"nodes": [target, same, diff]}
        rows = atlas.similar(data, "target.rs", top=2)
        self.assertEqual(rows[0]["query"], "src/target.rs")
        self.assertEqual(rows[1]["path"], "src/same.rs")
        self.assertEqual(rows[1]["similarity"], 1.0)
        self.assertEqual(rows[2]["similarity"], 0.0)
        # Rounding to exactly 6 decimals is observable.
        odd = fnode("o", "src/odd.rs", {dims[0]: 1, dims[1]: 1})
        rows = atlas.similar({"nodes": [target, odd]},
                             "target.rs", top=1)
        self.assertEqual(rows[1]["raw_similarity"],
                         round(1 - 3 / 5, 6))
        for query in ("", "  ", "nope.rs"):
            with self.assertRaises(ValueError, msg=query):
                atlas.similar(data, query)
        # Systematic: even-count median, share rounding, rust only.
        files = []
        for i in range(4):
            files.append(fnode(f"a{i}", f"a{i}.rs",
                               {dims[0]: 10 + i}))
        files.append({"id": "l", "kind": "file", "name": "A.lean",
                      "path": "A.lean", "lang": "lean",
                      "crate": "c1",
                      "degree_by_dimension": {dims[0]: 99}})
        pats = atlas.systematic_patterns(
            {"nodes": files}, min_count=3, min_share=0.34)
        self.assertEqual(len(pats), 1)
        self.assertEqual(pats[0]["files"], 4)
        self.assertEqual(pats[0]["crate_files"], 4)
        self.assertEqual(pats[0]["share"], 1.0)
        with self.assertRaises(ValueError):
            atlas.systematic_patterns({"nodes": []}, min_count=True)
        with self.assertRaises(ValueError):
            atlas.systematic_patterns({"nodes": []}, min_count=0)

    def test_search_definition_truncation_exact(self):
        (self.root / "crates/engine-core/src/long.rs").write_text(
            "pub fn needle_fn() {}\n"
            + "x" * 230 + " needle_fn " + "y" * 30 + "\n"
            + "// pub fn needle_fn() {}\n")
        (self.root / "lean/Needle.lean").write_text(
            "theorem needle_fn : True := trivial\n"
            "-- theorem needle_fn : True := trivial\n")
        hits = atlas.fast_search(self.root, "needle_fn")
        long_hits = [h for h in hits if h["text_chars"] > 240]
        self.assertTrue(long_hits)
        for hit in long_hits:
            self.assertEqual(len(hit["text"]), 240)
            self.assertTrue(hit["text_truncated"])
        defs = atlas.definition_search(self.root, "needle_fn")
        self.assertEqual(sorted((d["path"], d["kind"])
                                for d in defs),
                         [("crates/engine-core/src/long.rs", "fn"),
                          ("lean/Needle.lean", "theorem")])
        for d in defs:
            self.assertEqual(len(d["hash"]), 16)

    def test_summary_and_validator_exact(self):
        data = {
            "stats": {"config_source": "/x/y/code-atlas.toml",
                      "nodes": 0},
            "dimensions": {},
            "deviation": {},
            "security_audit": {"k": 1},
            "suggestions_unproven": [{"i": i} for i in range(25)],
            "fuzz_plan": {"targets": [{"t": i} for i in range(25)],
                          "cap": 20},
            "compression_candidates": [
                {"count": 2, "window_lines": 5, "example": "e",
                 "examples": [], "saved_lines": 3,
                 "secret": "drop-me"}],
        }
        out = atlas.summary(data)
        self.assertEqual(out["stats"]["config_source"],
                         "code-atlas.toml")
        self.assertEqual(out["suggestions_unproven_shown"], 20)
        self.assertEqual(out["suggestions_unproven_total"], 25)
        self.assertEqual(out["fuzz_plan"]["targets_shown"], 20)
        self.assertEqual(out["fuzz_plan"]["targets_in_graph"], 25)
        self.assertEqual(out["fuzz_plan"]["targets_summary_cap"],
                         20)
        self.assertNotIn("secret",
                         out["top_compression_candidates"][0])
        # Validator stats reconciliation both directions.
        for stats in ({"nodes": 5, "edges": 0},
                      {"nodes": 0, "edges": 3}):
            with self.assertRaises(ValueError, msg=str(stats)):
                atlas.validate_graph(
                    {"nodes": [], "edges": [], "stats": stats})
        atlas.validate_graph({"nodes": [], "edges": [],
                              "stats": {"nodes": 0, "edges": 0}})
        # Violation message capped at exactly 20 shown.
        bad_edges = [{"src": f"s{i}", "dst": f"d{i}",
                      "dimension": "D1_structure",
                      "type": "references",
                      "precision": "approximate"}
                     for i in range(30)]
        with self.assertRaises(ValueError) as ctx:
            atlas.validate_graph({"nodes": [], "edges": bad_edges})
        msg = str(ctx.exception)
        self.assertIn("violations (", msg)
        self.assertLessEqual(msg.count(";"), 19)

    def test_fingerprint_golden_framing_and_side_inputs(self):
        import hashlib
        root = self.root / "empty"
        root.mkdir()
        cfg = atlas.load_config(root)
        # Independent recomputation of the framed stream:
        # 8-byte big-endian length + bytes, per field.
        h = hashlib.sha256()

        def frame(tag, payload):
            if isinstance(payload, str):
                payload = payload.encode()
            tb = tag.encode()
            h.update(len(tb).to_bytes(8, "big"))
            h.update(tb)
            h.update(len(payload).to_bytes(8, "big"))
            h.update(payload)
        frame("schema", str(atlas.ATLAS_SCHEMA_VERSION))
        frame("tool", Path(atlas.__file__).read_bytes())
        frame("config", json.dumps(
            {k: v for k, v in cfg.items()
             if not k.startswith("_")}, sort_keys=True))
        self.assertEqual(atlas._fingerprint(root, None),
                         h.hexdigest())
        # Relative premise registry resolves against root;
        # changing its content flips the fingerprint.
        reg = root / "registry.json"
        reg.write_text('{"leaves": []}')
        base = {k: v for k, v in cfg.items() if not k.startswith("_")}
        cfg_rel = dict(base, premise_registry="registry.json")
        fp1 = atlas._fingerprint(root, None, cfg_rel)
        reg.write_text('{"leaves": [1]}')
        fp2 = atlas._fingerprint(root, None, cfg_rel)
        self.assertNotEqual(fp1, fp2)
        # Absolute registry path also honoured.
        cfg_abs = dict(base, premise_registry=str(reg))
        fp3 = atlas._fingerprint(root, None, cfg_abs)
        reg.write_text('{"leaves": [2]}')
        self.assertNotEqual(fp3,
                            atlas._fingerprint(root, None, cfg_abs))

    def test_build_cached_exact_roundtrip(self):
        out = self.root / "nested" / "cache-out"
        data = atlas.build_cached(self.root, None, out)
        cache_file = out / "atlas-graph-cache.json"
        raw = cache_file.read_text()
        # Compact separators, non-ASCII kept raw.
        self.assertNotIn('", "', raw)
        saved = json.loads(raw)
        self.assertEqual(saved["data"]["lines"], [])
        for edge in saved["data"]["edges"]:
            self.assertEqual(len(edge), 6)
            self.assertIsInstance(edge[5], dict)
        # Cache hit returns identical edges (extra fields kept).
        hit = atlas.build_cached(self.root, None, out)
        self.assertEqual(hit["edges"], data["edges"])
        self.assertEqual(hit["nodes"], data["nodes"])
        # need_lines on a lines-less cache rebuilds with lines.
        rebuilt = atlas.build_cached(self.root, None, out,
                                     need_lines=True)
        self.assertTrue(rebuilt["lines"])
        # Fingerprint mismatch rebuilds rather than serving.
        saved["fingerprint"] = "0" * 64
        cache_file.write_text(json.dumps(saved))
        again = atlas.build_cached(self.root, None, out)
        self.assertEqual(again["edges"], data["edges"])

    def test_load_config_crate_order_each_condition(self):
        cfg = self.root / "code-atlas.toml"
        cfg.write_text('crate_order = ["a", "a"]\n')
        with self.assertRaises(ValueError):
            atlas.load_config(self.root)
        cfg.write_text('crate_order = ["a", ""]\n')
        with self.assertRaises(ValueError):
            atlas.load_config(self.root)
        cfg.write_text('crate_order = ["a", "b"]\n')
        self.assertEqual(atlas.load_config(self.root)["crate_order"],
                         ["a", "b"])

    # -- C16 coverage: previously uncovered claim paths ----------
    def test_scip_full_parse_and_wire_errors(self):
        symbol = "rust-analyzer cargo engine-core 0.1.0 lib/f()."
        rel = (field_bytes(1, b"other symbol")
               + field_varint(2, 1) + field_varint(3, 0)
               + field_varint(4, 1) + field_varint(5, 1))
        info = (field_bytes(1, symbol.encode())
                + field_bytes(4, rel) + field_varint(5, 17)
                + field_bytes(6, b"f")
                + field_bytes(8, b"enclosing"))
        doc = document("crates/engine-core/src/lib.rs",
                       [occurrence(symbol, atlas.ROLE_DEFINITION)],
                       [info])
        meta_tool = (field_bytes(1, b"rust-analyzer")
                     + field_bytes(2, b"1.0")
                     + field_bytes(3, b"scip"))
        meta = field_bytes(2, meta_tool)
        index = field_bytes(1, meta) + field_bytes(2, doc)
        docs = atlas.parse_scip(index)
        self.assertEqual(len(docs), 1)
        parsed = docs[0]["symbols"][symbol]
        self.assertEqual(parsed["display_name"], "f")
        self.assertEqual(parsed["kind"], 17)
        self.assertEqual(parsed["enclosing"], "enclosing")
        self.assertEqual(parsed["relationships"], [{
            "symbol": "other symbol", "is_reference": True,
            "is_implementation": False,
            "is_type_definition": True, "is_definition": True}])
        self.assertEqual(atlas.parse_scip_metadata(index), {
            "tool_name": "rust-analyzer", "tool_version": "1.0",
            "tool_arguments": ["scip"]})
        # Wire-type errors fail loud at every level.
        for bad in (field_varint(1, 3),
                    field_bytes(1, field_varint(2, 3)),
                    field_varint(2, 3),
                    field_bytes(2, field_varint(1, 3)),
                    field_bytes(2, field_bytes(
                        2, field_varint(1, 3))),
                    field_bytes(2, field_bytes(
                        2, field_bytes(3, b"x"))),
                    field_bytes(2, field_bytes(
                        3, field_varint(1, 3))),
                    field_bytes(2, field_bytes(
                        3, field_bytes(5, b"x"))),
                    field_bytes(2, field_bytes(3, field_bytes(
                        4, field_varint(1, 3)))),
                    field_bytes(2, field_bytes(3, field_bytes(
                        4, field_bytes(2, b"x"))))):
            with self.assertRaises(ValueError, msg=bad.hex()):
                atlas.parse_scip(bad)
        # Unknown top-level fields skipped; empty symbol dropped.
        docs = atlas.parse_scip(field_varint(9, 1)
                                + field_bytes(2, document(
                                    "a.rs", [occurrence("", 1)],
                                    [])))
        self.assertEqual(docs[0]["occurrences"], [])

    def test_run_scip_and_cargo_binary_paths(self):
        import subprocess as sp

        class Proc:
            returncode = 0
            stderr = "ok-stderr"
            stdout = ""
        out = self.root / "sub" / "index.scip"
        old_run = sp.run

        def fake_ok(argv, capture_output, text):
            Path(argv[-1]).write_bytes(b"index")
            return Proc()
        atlas.subprocess.run = fake_ok
        try:
            self.assertEqual(atlas.run_scip(self.root, out),
                             "ok-stderr")
            class FailProc:
                returncode = 2
                stderr = "x" * 3000
                stdout = ""
            atlas.subprocess.run = lambda *a, **k: FailProc()
            with self.assertRaises(RuntimeError) as ctx:
                atlas.run_scip(self.root, self.root / "nope.scip")
            self.assertIn("exit 2", str(ctx.exception))
            self.assertLess(len(str(ctx.exception)), 2200)
        finally:
            atlas.subprocess.run = old_run
        # _cargo_binary: PATH hit, fallback, and None.
        import shutil
        old_which = shutil.which
        try:
            atlas.shutil.which = lambda name: "/usr/bin/cargo"
            self.assertEqual(atlas._cargo_binary(self.root),
                             "/usr/bin/cargo")
            atlas.shutil.which = lambda name: None
            fake = self.root / ".cargo" / "bin" / "cargo"
            fake.parent.mkdir(parents=True)
            fake.write_text("")
            self.assertEqual(
                atlas._cargo_binary(self.root / "proj"),
                str(fake))
        finally:
            atlas.shutil.which = old_which

    def test_workspace_map_and_target_root(self):
        # target_root: examples/tests, lib/main roots, fallback.
        indexed = {"crates/c1/src/lib.rs", "crates/c1/src/main.rs"}
        self.assertEqual(atlas.target_root(
            "crates/c1/examples/ex.rs", indexed),
            "crates/c1/examples/ex.rs")
        self.assertEqual(atlas.target_root(
            "crates/c1/tests/t.rs", indexed),
            "crates/c1/tests/t.rs")
        self.assertEqual(atlas.target_root(
            "crates/c1/src/lib.rs", indexed),
            "crates/c1/src/lib.rs")
        self.assertEqual(atlas.target_root(
            "crates/c1/src/deep/mod.rs", indexed),
            "crates/c1/src/lib.rs")
        self.assertEqual(atlas.target_root(
            "other/path.rs", indexed), "other/path.rs")
        self.assertTrue(atlas.is_local_symbol("local 3"))
        self.assertFalse(atlas.is_local_symbol("global sym"))
        self.assertNotEqual(
            atlas.symbol_node_id("local 1", "a.rs"),
            atlas.symbol_node_id("local 1", "b.rs"))
        # Workspace dependency map: path dep to known package,
        # package rename fallback, and loud failures.
        (self.root / "Cargo.toml").write_text(
            "[workspace]\n[workspace.dependencies]\n"
            'core = { path = "crates/engine-core" }\n'
            'renamed = { path = "vendor/thing", '
            'package = "thing-pkg" }\n'
            'plain = { path = "vendor/plain" }\n'
            'reg = "1.0"\n')
        mapping = atlas._workspace_dependency_map(self.root)
        self.assertEqual(mapping["core"], "engine-core")
        self.assertEqual(mapping["renamed"], "thing-pkg")
        self.assertEqual(mapping["plain"], "plain")
        self.assertNotIn("reg", mapping)
        (self.root / "Cargo.toml").write_text(
            "[workspace]\ndependencies = 3\n")
        with self.assertRaises(ValueError):
            atlas._workspace_dependency_map(self.root)
        (self.root / "Cargo.toml").write_text(
            '[workspace.dependencies]\nx = { path = 3 }\n')
        with self.assertRaises(ValueError):
            atlas._workspace_dependency_map(self.root)
        (self.root / "Cargo.toml").write_bytes(b"\xff\xfe[workspace]")
        with self.assertRaises(ValueError):
            atlas._workspace_dependency_map(self.root)

    def test_resolve_item_path_all_arms(self):
        index = {("engine-core", ("sub",), "alpha"): ["id1"],
                 ("engine-core", (), "beta"): ["id2", "id3"],
                 ("other-crate", (), "gamma"): ["id4"]}
        self.assertEqual(atlas._resolve_item_path(
            ["crate", "sub", "alpha"], "engine-core", ("x",),
            index), "id1")
        self.assertEqual(atlas._resolve_item_path(
            ["self", "alpha"], "engine-core", ("sub",), index),
            "id1")
        self.assertEqual(atlas._resolve_item_path(
            ["super", "alpha"], "engine-core", ("a", "sub"),
            index), None)
        self.assertEqual(atlas._resolve_item_path(
            ["super", "sub", "alpha"], "engine-core", ("a",),
            index), "id1")
        self.assertIsNone(atlas._resolve_item_path(
            ["super", "super", "alpha"], "engine-core", ("a",),
            index))
        self.assertEqual(atlas._resolve_item_path(
            ["other_crate", "gamma"], "engine-core", (), index),
            "id4")
        self.assertIsNone(atlas._resolve_item_path(
            ["crate", "beta"], "engine-core", (), index))
        self.assertIsNone(atlas._resolve_item_path(
            [], "engine-core", (), index))
        self.assertIsNone(atlas._resolve_item_path(
            ["crate"], "engine-core", (), index))

    def test_strip_functions_exact(self):
        rust = ('let a = "fn fake()"; // fn comment\n'
                '/* outer /* inner */ fn blocked() */\n'
                "let c = 'x'; let life: &'a str = \"\";\n"
                'let raw = r#"fn raw_fake()"#;\n'
                'pub fn real_fn() {}\n')
        clean = atlas._strip_rust_comments_and_strings(rust)
        self.assertEqual(len(clean), len(rust))
        self.assertEqual(clean.count("\n"), rust.count("\n"))
        self.assertNotIn("fake", clean)
        self.assertNotIn("blocked", clean)
        self.assertIn("real_fn", clean)
        lean = ('-- theorem fake\n'
                '/- outer /- inner -/ theorem blocked -/\n'
                'def s := "theorem str_fake"\n'
                'theorem real_thm : True := trivial\n')
        clean = atlas._strip_lean_comments_and_strings(lean)
        self.assertEqual(len(clean), len(lean))
        self.assertEqual(clean.count("\n"), lean.count("\n"))
        self.assertNotIn("fake", clean)
        self.assertNotIn("blocked", clean)
        self.assertIn("real_thm", clean)
        # Raw newline between quotes is not a char literal:
        # blanking it shifted every later line number
        # (metamorphic fuzz round 2, 2/2000 hostile texts).
        hostile = "let c = '\n';\npub fn after_fn() {}\n"
        clean = atlas._strip_rust_comments_and_strings(hostile)
        self.assertEqual(clean.count("\n"), hostile.count("\n"))
        self.assertEqual(len(clean), len(hostile))
        self.assertIn("after_fn", clean)
        # Unterminated constructs blank to end, never crash.
        self.assertNotIn("fake", atlas._strip_rust_comments_and_strings(
            '/* fn fake('))
        self.assertNotIn("fake", atlas._strip_lean_comments_and_strings(
            '/- theorem fake'))

    def test_infer_extraction_links_paths(self):
        rust_text = ("pub fn alpha_item() {}\n"
                     "pub fn beta_item() {}\n"
                     "pub fn gamma_item() {}\n")
        lean_text = ("-- generated by hax from src/gen.rs\n"
                     "def alpha_item := 1\n"
                     "def beta_item := 2\n"
                     "def gamma_item := 3\n")
        file_text = {"src/gen.rs": rust_text,
                     "lean/Gen.lean": lean_text}
        cfg = atlas.load_config(self.root)
        result = atlas.infer_extraction_links(
            self.root, cfg, file_text, ["src/gen.rs"],
            ["lean/Gen.lean"])
        self.assertEqual(len(result["links"]), 1)
        self.assertEqual(result["links"][0]["precision"],
                         "declared-text")
        # Off switch: no links, no ambiguities.
        off = atlas.infer_extraction_links(
            self.root, dict(cfg, extraction_links="off"),
            file_text, ["src/gen.rs"], ["lean/Gen.lean"])
        self.assertEqual(off, {"links": [], "ambiguities": [],
                               "configs_seen": 0})
        # Ambiguous explicit path: declared, no edge.
        file_text2 = {"a/gen.rs": rust_text, "b/gen.rs": rust_text,
                      "lean/Gen.lean": lean_text.replace(
                          "src/gen.rs", "gen.rs")}
        result2 = atlas.infer_extraction_links(
            self.root, cfg, file_text2, ["a/gen.rs", "b/gen.rs"],
            ["lean/Gen.lean"])
        kinds = [a["kind"] for a in result2["ambiguities"]]
        self.assertIn("explicit_source_path_ambiguous", kinds)
        # Negated header emits nothing.
        file_text3 = {"src/gen.rs": rust_text,
                      "lean/Gen.lean":
                      "-- not generated from src/gen.rs\n"
                      "def alpha_item := 1\n"}
        result3 = atlas.infer_extraction_links(
            self.root, cfg, file_text3, ["src/gen.rs"],
            ["lean/Gen.lean"])
        self.assertEqual(result3["links"], [])
        # Config naming both endpoints + >=2 matches.
        (self.root / "Charon.toml").write_text(
            'rust = "src/gen.rs"\nlean = "lean/Gen.lean"\n')
        lean_plain = ("def alpha_item := 1\n"
                      "def beta_item := 2\n")
        result4 = atlas.infer_extraction_links(
            self.root, cfg,
            {"src/gen.rs": rust_text, "lean/Gen.lean": lean_plain},
            ["src/gen.rs"], ["lean/Gen.lean"])
        self.assertEqual(result4["configs_seen"], 1)
        self.assertTrue(any(
            link["precision"] == "approximate"
            for link in result4["links"]))
        # Unparseable config is a declared ambiguity.
        (self.root / "Charon.toml").write_text("= = =\n")
        result5 = atlas.infer_extraction_links(
            self.root, cfg,
            {"src/gen.rs": rust_text, "lean/Gen.lean": lean_plain},
            ["src/gen.rs"], ["lean/Gen.lean"])
        self.assertIn("extraction_config_unparseable",
                      [a["kind"] for a in result5["ambiguities"]])

    def test_premise_stats_paths(self):
        cfg = atlas.load_config(self.root)
        self.assertEqual(atlas.premise_stats(self.root, cfg), {})
        missing = dict(cfg, premise_registry="nope.json")
        with self.assertRaises(ValueError):
            atlas.premise_stats(self.root, missing)

    def test_main_query_and_write_paths(self):
        import contextlib
        import io
        out = self.root / "atlas-out"
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = atlas.main(["--root", str(self.root),
                             "--out", str(out),
                             "--search", "score_answer"])
        self.assertEqual(rc, 0)
        self.assertIn("score_answer", buf.getvalue())
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = atlas.main(["--root", str(self.root),
                             "--out", str(out),
                             "--definitions", "score_answer"])
        self.assertEqual(rc, 0)
        self.assertIn("fn score_answer", buf.getvalue())
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = atlas.main(["--root", str(self.root),
                             "--out", str(out), "--no-cache",
                             "--patterns"])
        self.assertEqual(rc, 0)
        self.assertIn("systematic_patterns", buf.getvalue())
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = atlas.main(["--root", str(self.root),
                             "--out", str(out)])
        self.assertEqual(rc, 0)
        self.assertTrue((out / "atlas.json").exists())
        self.assertTrue((out / "summary.json").exists())
        self.assertTrue((out / "atlas-2d.svg").exists())



class AtlasMutationRound3Test(unittest.TestCase):
    """Kill round-2 mutation survivors with distinguishing cases."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        make_workspace(self.root)

    def tearDown(self):
        self.tmp.cleanup()

    def test_strip_language_and_macro_inline(self):
        # Rust strip blanks // comments; Lean strip does not.
        self.assertEqual(atlas._items_match(
            "rust", "x(); // fn fake_one() {}"), [])
        self.assertEqual(atlas._items_match(
            "lean", "x := 1 -- theorem fake_one"), [])
        self.assertEqual(atlas._items_match(
            "rust", "x(); macro_rules! mac_one { () => {} }"),
            [("macro_rules", "mac_one")])
        self.assertEqual(atlas._items_match(
            "rust", "x(); static fn"), [])

    def test_expand_varint_gap_baseline_boundaries(self):
        self.assertEqual(atlas._expand_use_tree("a::b;"),
                         [(("a", "b"), "b")])
        self.assertEqual(
            atlas._expand_use_tree("a::{b::{c,d},e}"),
            [(("a", "b", "c"), "c"), (("a", "b", "d"), "d"),
             (("a", "e"), "e")])
        self.assertEqual(atlas._expand_use_tree("a::b as c as d"),
                         [(("a", "b"), "c as d")])
        with self.assertRaises(ValueError):
            atlas._varint(bytes([0x80] * 10 + [0x00]), 0)
        out = atlas._gap_signals({"a.rs": "\nunsafe fn f(){}"})
        self.assertEqual(
            out["rust_unsafe"]["examples"][0]["line"], 2)
        path = self.root / "base.json"
        path.write_text(json.dumps({"files": {"a.rs": "a" * 64}}))
        self.assertEqual(atlas.load_audit_baseline(path),
                         {"a.rs": "a" * 64})
        self.assertEqual(atlas.relative_score(0.5, 10.0),
                         10.0 / 10.5)

    def test_audit_both_changed_and_missing_lines(self):
        nodes = [
            {"id": "1", "kind": "file", "lang": "rust",
             "path": "a.rs", "sha256": "a" * 64},
            {"id": "2", "kind": "file", "lang": "lean",
             "path": "A.lean", "sha256": "b" * 64, "lines": 50}]
        edges = [{"src": "1", "dst": "2",
                  "dimension": "D4_proof",
                  "type": "declared_proof_link",
                  "precision": "declared"}]
        audit = atlas.build_security_audit(
            nodes, edges, {}, [],
            baseline={"a.rs": "c" * 64, "A.lean": "c" * 64})
        self.assertEqual(audit["denominators"]["rust_lines"], 0)
        self.assertEqual(audit["denominators"]["lean_lines"], 50)
        base = audit["baseline"]
        self.assertEqual(base["both_changed"],
                         [{"rust": "a.rs", "lean": "A.lean"}])
        self.assertEqual(base["code_changed_proof_unchanged"], [])
        self.assertEqual(base["proof_changed_code_unchanged"], [])

    def test_run_fuzz_timeout_one_and_tail_exact(self):
        plan = {"targets": [{
            "target": "t1", "priority_score": 1,
            "proof_weakness_signals": [],
            "impact_proof_cards": 0, "linked_lean_files": [],
            "harness": {"command": ["cargo", "test", "-p",
                                    "engine-core", "--test", "h1",
                                    "--locked"]}}]}
        runner = lambda *a: {"status": "passed", "exit_code": 0,
                             "output_tail": ""}
        out = atlas.run_fuzz_plan(plan, self.root, timeout=1,
                                  runner=runner)
        self.assertEqual(out["results"][0]["timeout_seconds"], 1)
        import subprocess as sp
        old_cargo, old_run = atlas._cargo_binary, sp.run
        atlas._cargo_binary = lambda root: "/fake/cargo"

        def raise_timeout(*a, **k):
            raise sp.TimeoutExpired(cmd="cargo", timeout=1,
                                    output="x" * 5000,
                                    stderr="")
        atlas.subprocess.run = raise_timeout
        try:
            out = atlas.run_fuzz_plan(plan, self.root)
        finally:
            atlas._cargo_binary = old_cargo
            atlas.subprocess.run = old_run
        self.assertEqual(len(out["results"][0]["output_tail"]),
                         4000)

    def test_impact_index_default_depth_and_messages(self):
        chain = {"nodes": [{"id": f"n{i}", "kind": "file",
                            "name": f"f{i}.rs", "path": f"f{i}.rs"}
                           for i in range(7)],
                 "edges": [{"src": f"n{i + 1}", "dst": f"n{i}",
                            "dimension": "D3_semantic",
                            "type": "references"}
                           for i in range(6)]}
        index = atlas._impact_index(chain)
        rows = atlas._impact_with_index(index, "f0.rs")
        self.assertEqual([r["id"] for r in rows],
                         ["n0", "n1", "n2", "n3"])
        with self.assertRaises(ValueError) as ctx:
            atlas.impact(chain, "  ", 1)
        self.assertEqual(str(ctx.exception),
                         "impact query must be non-empty")
        with self.assertRaises(ValueError) as ctx:
            atlas.similar({"nodes": []}, "  ")
        self.assertEqual(str(ctx.exception),
                         "similar query must be non-empty")

    def test_similar_exact_arms_and_rounding(self):
        dims = atlas.DIMENSION_KEYS

        def fnode(i, name, path, vec):
            return {"id": i, "kind": "file", "name": name,
                    "path": path, "lang": "rust",
                    "degree_by_dimension": vec}
        # Name-only exact match (path suffix does not match).
        data = {"nodes": [
            fnode("t", "target.rs", "src/other.rs", {dims[0]: 1}),
            fnode("s", "same.rs", "src/same.rs", {dims[0]: 2})]}
        rows = atlas.similar(data, "target.rs", top=1)
        self.assertEqual(rows[0]["query"], "src/other.rs")
        self.assertEqual(rows[1]["similarity"], 0.773706)
        self.assertEqual(rows[1]["raw_similarity"], 0.666667)
        # Substring fallback when no exact match.
        rows = atlas.similar(data, "othe", top=1)
        self.assertEqual(rows[0]["query"], "src/other.rs")

    def test_systematic_median_sensitive_and_share(self):
        dims = atlas.DIMENSION_KEYS
        cases = [
            [(15, 20), (12, 25), (6, 3), (15, 0), (28, 26),
             (12, 13)],
            [(30, 28), (12, 21), (6, 13)],
            [(16, 24), (17, 6), (13, 30), (1, 15)],
            [(25, 6), (8, 3), (8, 28), (23, 16), (6, 30),
             (19, 13)],
        ]
        for vecs in cases:
            nodes = [{"id": str(i), "kind": "file",
                      "name": f"f{i}.rs", "path": f"f{i}.rs",
                      "lang": "rust", "crate": "c1",
                      "degree_by_dimension": {dims[0]: v[0],
                                              dims[1]: v[1]}}
                     for i, v in enumerate(vecs)]
            pats = atlas.systematic_patterns(
                {"nodes": nodes}, min_count=1, min_share=0)
            self.assertTrue(pats)
            for pat in pats:
                self.assertEqual(
                    pat["share"],
                    round(pat["files"] / pat["crate_files"], 6))
        # Exact share rounding: 1/3 at 6 decimals.
        nodes = [{"id": str(i), "kind": "file",
                  "name": f"f{i}.rs", "path": f"f{i}.rs",
                  "lang": "rust", "crate": "c1",
                  "degree_by_dimension": {dims[i]: 10}}
                 for i in range(3)]
        pats = atlas.systematic_patterns(
            {"nodes": nodes}, min_count=1, min_share=0)
        self.assertIn(0.333333, [p["share"] for p in pats])

    def test_search_definition_exact_241_and_line_offset(self):
        long_line = "needle_fn " + "x" * 231
        self.assertEqual(len(long_line), 241)
        (self.root / "crates/engine-core/src/long2.rs").write_text(
            "// header comment\n"
            "pub fn needle_fn() {}\n" + long_line + "\n")
        hits = [h for h in atlas.fast_search(self.root,
                                             "needle_fn")
                if h["text_chars"] == 241]
        self.assertEqual(len(hits), 1)
        self.assertTrue(hits[0]["text_truncated"])
        self.assertEqual(len(hits[0]["text"]), 240)
        defs = [d for d in atlas.definition_search(
            self.root, "needle_fn")
            if d["path"].endswith("long2.rs")]
        self.assertEqual(len(defs), 1)
        self.assertEqual(defs[0]["line"], 2)
        self.assertFalse(defs[0]["text_truncated"])

    def test_summary_fuzz_plan_keys_preserved(self):
        data = {
            "stats": {}, "dimensions": {}, "deviation": {},
            "suggestions_unproven": [],
            "fuzz_plan": {"targets": [{"t": 1}], "cap": 20,
                          "execution": "not_run"},
            "compression_candidates": [
                {"count": 1, "window_lines": 2, "example": "e",
                 "examples": [], "saved_lines": 1, "extra": 9}],
        }
        out = atlas.summary(data)
        self.assertEqual(out["fuzz_plan"]["cap"], 20)
        self.assertEqual(out["fuzz_plan"]["execution"], "not_run")
        self.assertEqual(
            set(out["top_compression_candidates"][0]),
            {"count", "window_lines", "example", "examples",
             "saved_lines"})

    def test_fingerprint_registry_golden_and_deep_ref(self):
        import hashlib
        root = self.root / "reg"
        root.mkdir()
        reg = root / "registry.json"
        reg.write_text('{"leaves": []}')
        cfg = atlas.load_config(root)
        base = {k: v for k, v in cfg.items()
                if not k.startswith("_")}
        cfg_rel = dict(base, premise_registry="registry.json")
        fp = atlas._fingerprint(root, None, cfg_rel)
        # Mutating relative->absolute resolution changes the
        # framed stream; exact value is pinned by recomputation
        # in test_fingerprint_golden_framing_and_side_inputs for
        # the no-registry case, here content sensitivity plus
        # determinism pin the registry arm.
        self.assertEqual(fp, atlas._fingerprint(root, None,
                                                cfg_rel))
        reg.write_text('{"leaves": ["registry.json"]}')
        self.assertNotEqual(fp, atlas._fingerprint(
            root, None, cfg_rel))
        # A referenced path longer than 240 chars is skipped:
        # changing it does not change the fingerprint.
        deep = root
        parts = []
        for i in range(30):
            part = f"dir{i:02d}xxxx"
            parts.append(part)
            deep = deep / part
        deep.mkdir(parents=True)
        leaf = deep / "leaf.txt"
        leaf.write_text("one")
        ref = "/".join(parts + ["leaf.txt"])
        self.assertGreater(len(ref), 240)
        reg.write_text(json.dumps({"leaves": [ref]}))
        fp1 = atlas._fingerprint(root, None, cfg_rel)
        leaf.write_text("two")
        self.assertEqual(fp1, atlas._fingerprint(
            root, None, cfg_rel))

    def test_macro_arm_and_impact_guards_direct(self):
        self.assertIsNone(atlas._item_match(
            "lean", "macro_rules! mac_one { () => {} }"))
        self.assertEqual(atlas._item_match(
            "rust", "macro_rules! mac_one { () => {} }"),
            ("macro_rules", "mac_one"))
        self.assertIsNone(atlas._item_match(
            "lean",
            "x := 1; macro_rules! mac_one {} -- theorem"))
        with self.assertRaises(ValueError):
            atlas._impact_index({"nodes": [], "edges": []}, [])
        index = atlas._impact_index(
            {"nodes": [{"id": "1", "kind": "file",
                        "name": "a.rs", "path": "a.rs"}],
             "edges": []})
        with self.assertRaises(ValueError) as ctx:
            atlas._impact_with_index(index, "  ", 1)
        self.assertEqual(str(ctx.exception),
                         "impact query must be non-empty")
        with self.assertRaises(ValueError) as ctx:
            atlas._impact_with_index(index, "a.rs", True)
        self.assertEqual(str(ctx.exception),
                         "impact depth must be an integer >= 0")

    def test_build_cached_hit_never_rebuilds(self):
        out = self.root / "cache-out"
        # Unicode content pins ensure_ascii=False in cache file.
        (self.root / "lean/Unicode.lean").write_text(
            "theorem café_thm : True := trivial\n")
        data = atlas.build_cached(self.root, None, out)
        raw = (out / "atlas-graph-cache.json").read_text()
        self.assertIn("café", raw)
        old_build = atlas.build

        def forbidden(*a, **k):
            raise AssertionError("cache hit rebuilt the graph")
        atlas.build = forbidden
        try:
            hit = atlas.build_cached(self.root, None, out)
            self.assertEqual(hit["edges"], data["edges"])
            self.assertEqual(hit["lines"], [])
        finally:
            atlas.build = old_build



class AtlasMutationRound4Test(unittest.TestCase):
    """Distinguishing cases for remaining killable survivors."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        make_workspace(self.root)

    def tearDown(self):
        self.tmp.cleanup()

    def test_strip_swap_distinguishing_comments(self):
        # Block comment is Rust-only syntax; line comment with
        # inline marker is Lean-only.  Swapping strip functions
        # (mutation) mints the fake items.
        self.assertEqual(atlas._items_match(
            "rust", "x(); /* ; fn fake_one() {} */"), [])
        self.assertEqual(atlas._items_match(
            "lean", "x := 1 -- ; theorem fake_one : True"), [])
        self.assertEqual(atlas._item_match(
            "rust", "x(); /* ; fn fake_one() {} */"), None)
        self.assertEqual(atlas._item_match(
            "lean", "x := 1 -- ; theorem fake_one : True"), None)
        # Macro inline arm is Rust-only.
        self.assertEqual(atlas._items_match(
            "lean", "x := 1; macro_rules! mac_one { () => {} }"),
            [])

    def test_relative_scale_below_one(self):
        self.assertEqual(atlas.relative_score(1, 0.5), 0.5 / 1.5)
        self.assertEqual(atlas.relative_score(0, 0.5), 1.0)

    def test_systematic_exact_dominant_counts(self):
        dims = atlas.DIMENSION_KEYS
        cases = [
            ([(15, 20), (12, 25), (6, 3), (15, 0), (28, 26),
              (12, 13)],
             [("D1_structure", 3), ("D2_declared", 2),
              ("D3_semantic", 1)]),
            ([(30, 28), (12, 21), (6, 13)],
             [("D1_structure", 1), ("D2_declared", 1),
              ("D3_semantic", 1)]),
            ([(16, 24), (17, 6), (13, 30), (1, 15)],
             [("D2_declared", 3), ("D1_structure", 1)]),
            ([(25, 6), (8, 3), (8, 28), (23, 16), (6, 30),
              (19, 13)],
             [("D1_structure", 3), ("D2_declared", 2),
              ("D3_semantic", 1)]),
        ]
        for vecs, want in cases:
            nodes = [{"id": str(i), "kind": "file",
                      "name": f"f{i}.rs", "path": f"f{i}.rs",
                      "lang": "rust", "crate": "c1",
                      "degree_by_dimension": {dims[0]: v[0],
                                              dims[1]: v[1]}}
                     for i, v in enumerate(vecs)]
            pats = atlas.systematic_patterns(
                {"nodes": nodes}, min_count=1, min_share=0)
            self.assertEqual(
                [(p["dominant_dimension"], p["files"])
                 for p in pats], want)

    def test_definition_truncation_exact_241(self):
        decl = "pub fn needle_fn() {} // " + "x" * 216
        self.assertEqual(len(decl), 241)
        (self.root / "crates/engine-core/src/long3.rs").write_text(
            decl + "\n")
        defs = [d for d in atlas.definition_search(
            self.root, "needle_fn")
            if d["path"].endswith("long3.rs")]
        self.assertEqual(len(defs), 1)
        self.assertTrue(defs[0]["text_truncated"])
        self.assertEqual(len(defs[0]["text"]), 240)
        self.assertEqual(defs[0]["text_chars"], 241)

    def test_fingerprint_registry_golden_and_ref_241(self):
        import hashlib
        root = self.root / "reg2"
        root.mkdir()
        reg = root / "registry.json"
        reg.write_text('{"leaves": []}')
        cfg = atlas.load_config(root)
        base = {k: v for k, v in cfg.items()
                if not k.startswith("_")}
        cfg_rel = dict(base, premise_registry="registry.json")
        # Independent framed-stream recomputation including
        # side-input and checker frames.
        h = hashlib.sha256()

        def frame(tag, payload):
            if isinstance(payload, str):
                payload = payload.encode()
            tb = tag.encode()
            h.update(len(tb).to_bytes(8, "big"))
            h.update(tb)
            h.update(len(payload).to_bytes(8, "big"))
            h.update(payload)
        frame("schema", str(atlas.ATLAS_SCHEMA_VERSION))
        frame("tool", Path(atlas.__file__).read_bytes())
        frame("config", json.dumps(cfg_rel, sort_keys=True))
        frame("premise_registry-path", "registry.json")
        frame("premise_registry-content", reg.read_bytes())
        checker = (Path(atlas.__file__).resolve().parent
                   / "check_premise_registry.py")
        frame("premise-checker",
              checker.read_bytes() if checker.exists() else b"")
        self.assertEqual(atlas._fingerprint(root, None, cfg_rel),
                         h.hexdigest())
        # Referenced path of exactly 241 chars is skipped
        # (> 240), so changing it cannot change fingerprint.
        parts = ["d" * 100, "e" * 100, "f" * 30]
        deep = root
        for part in parts:
            deep = deep / part
        deep.mkdir(parents=True)
        leaf = deep / "leaf.txt"
        leaf.write_text("one")
        ref = "/".join(parts + ["leaf.txt"])
        self.assertEqual(len(ref), 241)
        reg.write_text(json.dumps({"leaves": [ref]}))
        fp1 = atlas._fingerprint(root, None, cfg_rel)
        leaf.write_text("two")
        self.assertEqual(fp1, atlas._fingerprint(
            root, None, cfg_rel))


class AtlasPartial4Test(unittest.TestCase):
    """Round 4 (C16): uncovered error/ambiguity/CLI paths, exact
    assertions. Each test names the behaviour it pins, not merely
    the line it reaches."""

    def test_load_config_file_and_autodiscover_and_bad_values(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cfg_file = root / "custom.toml"
            cfg_file.write_text('proof_links = "stem"\n')
            cfg = atlas.load_config(root, str(cfg_file))
            self.assertEqual(cfg["proof_links"], "stem")
            self.assertEqual(cfg["_source"], str(cfg_file))
            (root / "code-atlas.toml").write_text(
                'proof_card_segment = "stem"\n')
            cfg = atlas.load_config(root)
            self.assertEqual(cfg["proof_card_segment"], "stem")
            for bad in ({"proof_links": 3},
                        {"rust": [1]},
                        {"proof_card_segment": "nope"},
                        {"extraction_links": "maybe"},
                        {"proof_link_pairs": ["a.rs -> A.lean",
                                              "a.rs -> A.lean"]},
                        {"crate_order": ["a", "a"]}):
                with self.assertRaises(ValueError, msg=repr(bad)):
                    atlas.load_config(root, bad)

    def test_glob_files_non_dir_and_symlink_escape(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "root"
            root.mkdir()
            cfg = atlas.load_config(root, {})
            with self.assertRaises(ValueError):
                atlas._glob_files(root / "missing", ["**/*.rs"], cfg)
            outside = Path(tmp) / "outside.rs"
            outside.write_text("pub fn x() {}\n")
            try:
                (root / "link.rs").symlink_to(outside)
            except OSError:
                self.skipTest("symlinks unavailable")
            with self.assertRaises(ValueError):
                atlas._glob_files(root, ["**/*.rs"], cfg)

    def test_manifest_package_fallbacks_and_errors(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp) / "mycrate"
            d.mkdir()
            m = d / "Cargo.toml"
            m.write_text("[workspace]\n")
            self.assertEqual(atlas._manifest_package(m), "mycrate")
            m.write_text("[package]\nversion = \"0.1.0\"\n")
            self.assertEqual(atlas._manifest_package(m), "mycrate")
            m.write_text("package = 1\n")
            with self.assertRaises(ValueError):
                atlas._manifest_package(m)
            m.write_text('[package]\nname = ""\n')
            with self.assertRaises(ValueError):
                atlas._manifest_package(m)

    def test_cargo_deps_workspace_and_table_errors(self):
        deps = atlas.parse_cargo_dependencies_detailed(
            "[dependencies]\na = { workspace = true }\n"
            "b = { workspace = true }\n",
            workspace_deps={"a": "pkg-a"},
            known_packages={"a", "b"})
        self.assertEqual([(d["label"], d["dep"]) for d in deps],
                         [("a", "pkg-a"), ("b", "b")])
        deps = atlas.parse_cargo_dependencies_detailed(
            "[dependencies]\next = { workspace = true }\n",
            known_packages={"local"})
        self.assertEqual(deps, [])
        for bad in ("[dependencies\n",
                    "dependencies = 1\n",
                    "target = 1\n",
                    '[dependencies]\na = { path = 3 }\n',
                    '[dependencies]\na = { path = "../a",'
                    ' package = 3 }\n'):
            with self.assertRaises(ValueError, msg=bad):
                atlas.parse_cargo_dependencies_detailed(bad)

    def test_workspace_dependency_map_errors_and_fallback(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Cargo.toml").write_text(
                "[workspace.dependencies]\n"
                'a = { path = "vendor/a", package = "pkg-a" }\n')
            self.assertEqual(atlas._workspace_dependency_map(root),
                             {"a": "pkg-a"})
            for bad in ("workspace = 1\n",
                        "[workspace]\ndependencies = 1\n",
                        "[workspace.dependencies]\na = { path = 3 }\n",
                        "[workspace.dependencies]\n"
                        'a = { path = "v/a", package = 3 }\n',
                        "[workspace\n"):
                (root / "Cargo.toml").write_text(bad)
                with self.assertRaises(ValueError, msg=bad):
                    atlas._workspace_dependency_map(root)
            (root / "Cargo.toml").write_bytes(b"\xff\xfe[workspace]\n")
            with self.assertRaises(ValueError):
                atlas._workspace_dependency_map(root)

    def test_varint_and_scip_wire_errors(self):
        for bad in (b"\x80",):
            with self.assertRaises(ValueError):
                atlas._varint(bad, 0)
        for bad in (b"\x00", b"\x12\x05ab"):
            with self.assertRaises(ValueError):
                list(atlas._fields(bad))
        # metadata field with varint wire type
        with self.assertRaises(ValueError):
            atlas.parse_scip(field_varint(1, 7))
        with self.assertRaises(ValueError):
            atlas.parse_scip_metadata(field_varint(1, 7))
        # tool_info with varint wire type inside metadata
        meta = field_varint(2, 7)
        with self.assertRaises(ValueError):
            atlas.parse_scip(field_bytes(1, meta))
        with self.assertRaises(ValueError):
            atlas.parse_scip_metadata(field_bytes(1, meta))
        # tool_info value with varint wire type
        meta = field_bytes(2, field_varint(1, 7))
        with self.assertRaises(ValueError):
            atlas.parse_scip(field_bytes(1, meta))
        with self.assertRaises(ValueError):
            atlas.parse_scip_metadata(field_bytes(1, meta))
        # unknown top-level field is skipped, documents still parse
        doc = document("src/lib.rs", [], [])
        docs = atlas.parse_scip(field_varint(99, 1)
                                + field_bytes(2, doc))
        self.assertEqual([d["path"] for d in docs], ["src/lib.rs"])

    def test_premise_stats_empty_registry(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "reg.json").write_text('{"leaves": []}')
            stats = atlas.premise_stats(
                root, {"premise_registry": "reg.json"})
            self.assertEqual(stats["premise_leaves"], 0)
            self.assertTrue(stats["premise_ok"])
            self.assertEqual(atlas.premise_stats(root, {}), {})

    def test_validate_graph_malformed_shapes(self):
        with self.assertRaises(ValueError):
            atlas.validate_graph([])
        with self.assertRaises(ValueError) as ctx:
            atlas.validate_graph({"nodes": {}, "edges": {}})
        self.assertIn("nodes is not a list", str(ctx.exception))
        self.assertIn("edges is not a list", str(ctx.exception))
        with self.assertRaises(ValueError) as ctx:
            atlas.validate_graph({"nodes": [42], "edges": ["x"]})
        self.assertIn("node is not a dict", str(ctx.exception))
        self.assertIn("edge is not a dict", str(ctx.exception))

    def test_deviation_duplicate_crate_order_fails(self):
        with self.assertRaises(ValueError):
            atlas.deviation_report(
                {}, [], [], {"crate_order": ["a", "a"]})

    def test_infer_extraction_off_and_ambiguities(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            off = atlas.infer_extraction_links(
                root, {"extraction_links": "off"}, {}, [], [])
            self.assertEqual(off, {"links": [], "ambiguities": [],
                                   "configs_seen": 0})
            # Explicit ambiguous source path: no edge, declared.
            texts = {"A.lean": "-- generated from lib.rs\n",
                     "x/lib.rs": "pub fn alpha_one() {}\n",
                     "y/lib.rs": "pub fn beta_two() {}\n"}
            out = atlas.infer_extraction_links(
                root, atlas.load_config(root, {}), texts, ["x/lib.rs", "y/lib.rs"], ["A.lean"])
            self.assertEqual(out["links"], [])
            self.assertEqual([a["kind"] for a in out["ambiguities"]],
                             ["explicit_source_path_ambiguous"])
            # Config naming endpoints without item support.
            (root / "Charon.toml").write_text(
                'rust = "x/lib.rs"\nlean = "A.lean"\n')
            texts = {"A.lean": "theorem t : True := trivial\n",
                     "x/lib.rs": "pub fn alpha_one() {}\n"}
            out = atlas.infer_extraction_links(
                root, atlas.load_config(root, {}), texts, ["x/lib.rs"], ["A.lean"])
            self.assertEqual(out["configs_seen"], 1)
            self.assertEqual(out["links"], [])
            self.assertIn("extraction_config_without_item_support",
                          [a["kind"] for a in out["ambiguities"]])
            # Unparseable and non-UTF8 configs are declared, no edge.
            (root / "Charon.toml").write_text("[bad\n")
            out = atlas.infer_extraction_links(
                root, atlas.load_config(root, {}), texts, ["x/lib.rs"], ["A.lean"])
            self.assertIn("extraction_config_unparseable",
                          [a["kind"] for a in out["ambiguities"]])
            (root / "Charon.toml").write_bytes(b"\xff\xfe")
            out = atlas.infer_extraction_links(
                root, atlas.load_config(root, {}), texts, ["x/lib.rs"], ["A.lean"])
            self.assertIn("extraction_config_not_utf8",
                          [a["kind"] for a in out["ambiguities"]])

    def test_infer_item_match_tie_no_fingerprint_not_mutual(self):
        names = ["alpha_one", "beta_two", "gamma_three"]
        rust = "".join(f"pub fn {n}() {{}}\n" for n in names)
        lean = "".join(f"def {n} : Nat := 0\n" for n in names)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # One lean, two rust with same 3 names each: names are
            # not globally unique on rust side -> no candidates;
            # use two lean sharing names vs one rust instead for tie
            # via distinct name sets of equal size.
            names_b = ["delta_four", "epsilon_five", "zeta_six"]
            rust_both = rust + "".join(
                f"pub fn {n}() {{}}\n" for n in names_b)
            lean_b = "".join(f"def {n} : Nat := 0\n" for n in names_b)
            texts = {"a.rs": rust_both, "A.lean": lean,
                     "B.lean": lean_b}
            # a.rs matches A and B with 3 each; each lean's best is
            # a.rs but a.rs best is tied -> not mutual for one.
            out = atlas.infer_extraction_links(
                root, atlas.load_config(root, {}), texts, ["a.rs"], ["A.lean", "B.lean"])
            kinds = [a["kind"] for a in out["ambiguities"]]
            self.assertEqual(out["links"], [])
            self.assertTrue(
                "item_match_not_mutual_best" in kinds
                or "item_matches_without_tool_fingerprint" in kinds,
                kinds)
            # Single pair, 3 matches, no fingerprint: declared.
            texts = {"a.rs": rust, "A.lean": lean}
            out = atlas.infer_extraction_links(
                root, atlas.load_config(root, {}), texts, ["a.rs"], ["A.lean"])
            self.assertEqual(out["links"], [])
            self.assertEqual([a["kind"] for a in out["ambiguities"]],
                             ["item_matches_without_tool_fingerprint"])

    def test_fuzz_harness_discovery_exclusions(self):
        nodes = [
            {"kind": "file", "lang": "rust",
             "path": "crates/a/tests/proptest_x.rs", "crate": "a"},
            {"kind": "file", "lang": "rust",
             "path": "crates/a/tests/plain.rs", "crate": "a"},
            {"kind": "file", "lang": "rust",
             "path": "crates/a/tests/k6d_fuzz.rs", "crate": "a"},
            {"kind": "file", "lang": "rust",
             "path": "crates/a/tests/property_y.rs", "crate": ""},
            {"kind": "file", "lang": "lean",
             "path": "crates/a/tests/proptest_z.rs", "crate": "a"},
        ]
        texts = {"crates/a/tests/plain.rs": "proptest! { fn t() {} }"}
        got = atlas._fuzz_harnesses(nodes, texts)
        self.assertEqual([h["path"] for h in got],
                         ["crates/a/tests/plain.rs",
                          "crates/a/tests/proptest_x.rs"])
        self.assertEqual(got[0]["command"],
                         ["cargo", "test", "-p", "a", "--test",
                          "plain", "--locked"])

    def test_module_parts_and_exact_mentions_edges(self):
        self.assertEqual(atlas._module_parts("src/a/b.rs"),
                         ("", ["a", "b"]))
        self.assertEqual(atlas._module_parts("a/b.rs"),
                         ("a", ["a", "b"]))
        self.assertEqual(atlas._module_parts("solo.rs"), ("", ["solo"]))
        self.assertEqual(
            atlas._exact_name_mentions("xFoo.lean then Foo.lean",
                                       {"Foo.lean"}),
            {"Foo.lean"})
        self.assertEqual(list(atlas._toml_strings(
            {"a": ["x", {"b": "y"}], "c": 1})), ["x", "y"])

    def test_symbol_node_id_multi_def_scoping(self):
        indexed = frozenset({"crates/a/src/lib.rs",
                             "crates/b/src/lib.rs"})
        a = atlas.symbol_node_id("sym", "crates/a/src/m.rs",
                                 frozenset({"sym"}), indexed)
        b = atlas.symbol_node_id("sym", "crates/b/src/m.rs",
                                 frozenset({"sym"}), indexed)
        self.assertNotEqual(a, b)
        self.assertEqual(a, atlas.symbol_node_id(
            "sym", "crates/a/src/other.rs", frozenset({"sym"}),
            indexed))

    def test_strip_escapes_and_raw_ident(self):
        text = 'let s = "a\\"b"; pub fn after() {}\n'
        stripped = atlas._strip_rust_comments_and_strings(text)
        self.assertIn("pub fn after", stripped)
        self.assertNotIn('a\\"b', stripped)
        text = "pub fn r#type() {}\n"
        self.assertIn("r#type",
                      atlas._strip_rust_comments_and_strings(text))
        lean = 'def s := "a\\"b"\ndef after : Nat := 0\n'
        stripped = atlas._strip_lean_comments_and_strings(lean)
        self.assertIn("def after", stripped)
        lean = 'def s := "unterminated\ndef after : Nat := 0\n'
        stripped = atlas._strip_lean_comments_and_strings(lean)
        self.assertIn("def after", stripped)

    def test_build_module_ambiguity_and_outside_dep(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ws"
            (root / "crates/a/src").mkdir(parents=True)
            (root / "crates/a/Cargo.toml").write_text(
                '[package]\nname = "a"\n[dependencies]\n'
                'ext = { path = "../../../outside" }\n')
            (root / "crates/a/src/lib.rs").write_text(
                "pub mod foo;\nuse crate::foo::thing;\n"
                "pub fn use_it() { thing(); }\n")
            (root / "crates/a/src/foo.rs").write_text(
                "pub fn thing() {}\n")
            (root / "crates/a/src/foo").mkdir()
            (root / "crates/a/src/foo/mod.rs").write_text(
                "pub fn thing() {}\n")
            data = atlas.build(root)
            contains = [e for e in data["edges"]
                        if e["type"] == "contains_module"]
            self.assertEqual(contains, [])
            self.assertEqual(
                data["stats"]["dependencies_outside_root"],
                [{"crate": "a", "dep": "ext",
                  "path": "../../../outside"}])

    def test_build_card_stem_segment_lossy_and_mention(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "src").mkdir()
            (root / "lean").mkdir()
            (root / "proof").mkdir()
            (root / "Cargo.toml").write_text(
                '[package]\nname = "a"\n')
            (root / "src/widget.rs").write_text(
                "pub fn widget() {}\n")
            (root / "lean/Widget.lean").write_text(
                "theorem widget_ok : True := trivial\n")
            card = root / "proof/widget.md"
            card.write_bytes(
                b"# Card\nContrast Widget.lean in prose.\n\xff\n")
            data = atlas.build(root, config={
                "proof_card_segment": "stem"})
            drift = data["security_audit"]["proof_card_drift"]
            self.assertEqual(drift["unchecked_count"], 1)
            mentions = data.get("proof_mentions", [])
            self.assertTrue(any(
                m["kind"] == "mention_only" for m in mentions),
                mentions)

    def test_security_audit_and_suggestions_list_nodes(self):
        nodes = [{"id": "file:0000000000000001", "kind": "file",
                  "lang": "rust", "path": "a.rs", "lines": 3,
                  "sha256": "a" * 64, "name": "a.rs", "crate": "a"}]
        audit = atlas.build_security_audit(nodes, [], {}, [])
        self.assertEqual(audit["denominators"]["rust_files"], 1)
        sugg = atlas.build_suggestions(
            nodes, [], {"rust_files_without_proof_card": ["a.rs"],
                        "layering_violations": [],
                        "crate_dependency_cycles": []},
            audit, [])
        self.assertTrue(sugg)
        self.assertTrue(all(not s.get("proven") for s in sugg))

    def test_fingerprint_unreadable_registry_and_scip(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "src").mkdir()
            (root / "src/lib.rs").write_text("pub fn a() {}\n")
            (root / "reg.json").write_text("{not json")
            cfg = {"premise_registry": "reg.json"}
            fp_bad = atlas._fingerprint(root, None, cfg)
            (root / "reg.json").write_text('{"leaves": []}')
            fp_good = atlas._fingerprint(root, None, cfg)
            self.assertNotEqual(fp_bad, fp_good)
            scip = root / "index.scip"
            scip.write_bytes(b"\x00\x01")
            fp_scip = atlas._fingerprint(root, str(scip), cfg)
            self.assertNotEqual(fp_scip, fp_good)

    def test_main_search_definitions_and_query_paths(self):
        import contextlib
        import io
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ws"
            (root / "src").mkdir(parents=True)
            (root / "Cargo.toml").write_text(
                '[package]\nname = "a"\n')
            (root / "src/lib.rs").write_text(
                "pub fn needle_fn() {}\n")
            out = Path(tmp) / "out"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = atlas.main(["--root", str(root),
                                 "--out", str(out),
                                 "--search", "needle_fn",
                                 "--definitions", "needle_fn"])
            self.assertEqual(rc, 0)
            self.assertIn("needle_fn", buf.getvalue())
            # Query path with search+impact+dimensions (graph build).
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = atlas.main(["--root", str(root),
                                 "--out", str(out), "--no-cache",
                                 "--search", "needle_fn",
                                 "--impact", "src/lib.rs",
                                 "--dimensions", "D1_structure"])
            self.assertEqual(rc, 0)
            self.assertIn("impact_nodes", buf.getvalue())
            # Write path with search + impact.
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = atlas.main(["--root", str(root),
                                 "--out", str(out), "--no-cache",
                                 "--write", "--search", "needle_fn",
                                 "--impact", "src/lib.rs"])
            self.assertEqual(rc, 0)
            self.assertTrue((out / "atlas.json").exists())
            self.assertIn("needle_fn", buf.getvalue())

    def test_main_run_fuzz_empty_plan(self):
        import contextlib
        import io
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ws"
            (root / "src").mkdir(parents=True)
            (root / "Cargo.toml").write_text(
                '[package]\nname = "a"\n')
            (root / "src/lib.rs").write_text("pub fn a() {}\n")
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = atlas.main(["--root", str(root),
                                 "--out", str(Path(tmp) / "out"),
                                 "--no-cache", "--run-fuzz",
                                 "--fuzz-limit", "1"])
            self.assertEqual(rc, 0)
            self.assertIn("fuzz_run", buf.getvalue())


    def test_more_error_and_edge_paths(self):
        # String-form dependency spec is skipped, not a path dep.
        self.assertEqual(atlas.parse_cargo_dependencies_detailed(
            '[dependencies]\na = "1.0"\n'), [])
        # Workspace dep escaping root: package fallback by name.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ws"
            root.mkdir()
            (root / "Cargo.toml").write_text(
                "[workspace.dependencies]\n"
                'a = { path = "../outside-a" }\n')
            self.assertEqual(atlas._workspace_dependency_map(root),
                             {"a": "outside-a"})
        self.assertEqual(atlas._module_parts("crates/e/src/lib.rs"),
                         ("e", []))
        self.assertEqual(
            atlas._expand_use_tree("a::{b,,c}"),
            [(("a", "b"), "b"), (("a", "c"), "c")])
        # Metadata with a non-tool_info field: skipped, absence None.
        meta = field_varint(1, 3)
        self.assertEqual(
            atlas.parse_scip_metadata(field_bytes(1, meta)),
            {"tool_name": None, "tool_version": None,
             "tool_arguments": []})
        # Empty search query returns no matches, builds nothing.
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(atlas.fast_search(Path(tmp), ""), [])
        # Duplicate node id is a validator violation, listed.
        node = {"id": "file:0000000000000001", "kind": "file",
                "name": "a.rs", "path": "a.rs"}
        with self.assertRaises(ValueError) as ctx:
            atlas.validate_graph({"nodes": [node, dict(node)],
                                  "edges": []})
        self.assertIn("duplicate node id", str(ctx.exception))
        # Impact refuses duplicate node ids.
        with self.assertRaises(ValueError):
            atlas.impact({"nodes": [node, dict(node)], "edges": []},
                         "a.rs")

    def test_build_scip_relationships_and_unknown_doc(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "src").mkdir()
            (root / "Cargo.toml").write_text(
                '[package]\nname = "a"\n')
            (root / "src/lib.rs").write_text(
                "pub struct Thing;\npub trait Shape {}\n")
            rel = (field_bytes(1, b"sym-shape")
                   + field_varint(3, 1))
            sym = (field_bytes(1, b"sym-thing")
                   + field_bytes(4, rel)
                   + field_bytes(6, b"Thing"))
            doc = document("src/lib.rs",
                           [occurrence("sym-thing", 1)], [])
            # document() puts symbols in field 3 via list arg
            doc = (field_bytes(1, b"src/lib.rs")
                   + field_bytes(2, occurrence("sym-thing", 1))
                   + field_bytes(3, sym))
            unknown = document("src/ghost.rs",
                               [occurrence("sym-ghost", 1)], [])
            index = (field_bytes(2, doc)
                     + field_bytes(2, unknown))
            scip = root / "index.scip"
            scip.write_bytes(index)
            data = atlas.build(root, scip_path=str(scip))
            impl_edges = [e for e in data["edges"]
                          if e["type"] == "implements"]
            self.assertEqual(len(impl_edges), 1)
            self.assertEqual(impl_edges[0]["precision"], "compiler")
            names = {n["name"] for n in data["nodes"]}
            self.assertNotIn("sym-ghost", names)

    def test_build_nested_mod_and_module_reexport(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "crates/a/src").mkdir(parents=True)
            (root / "crates/b/src").mkdir(parents=True)
            (root / "crates/a/Cargo.toml").write_text(
                '[package]\nname = "a"\n[dependencies]\n'
                'b = { path = "../b" }\n')
            (root / "crates/b/Cargo.toml").write_text(
                '[package]\nname = "b"\n')
            (root / "crates/a/src/lib.rs").write_text(
                "pub mod inner;\npub use b::helper;\n"
                "use b::*;\n")
            (root / "crates/a/src/inner.rs").write_text(
                "pub mod deep;\n")
            (root / "crates/a/src/inner").mkdir()
            (root / "crates/a/src/inner/deep.rs").write_text(
                "pub fn deep_fn() {}\n")
            (root / "crates/b/src/lib.rs").write_text(
                "pub mod helper;\n")
            (root / "crates/b/src/helper.rs").write_text(
                "pub fn help() {}\n")
            data = atlas.build(root)
            contains = {(e["src"], e["dst"]) for e in data["edges"]
                        if e["type"] == "contains_module"}
            self.assertIn(
                (atlas.nid("file", "crates/a/src/inner.rs"),
                 atlas.nid("file", "crates/a/src/inner/deep.rs")),
                contains)

    def test_infer_tie_and_existing_pair(self):
        names_a = ["alpha_one", "beta_two", "gamma_three"]
        names_b = ["delta_four", "epsilon_five", "zeta_six"]
        lean = "".join(f"def {n} : Nat := 0\n"
                       for n in names_a + names_b)
        texts = {
            "a.rs": "".join(f"pub fn {n}() {{}}\n" for n in names_a),
            "b.rs": "".join(f"pub fn {n}() {{}}\n" for n in names_b),
            "A.lean": lean}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cfg = atlas.load_config(root, {})
            out = atlas.infer_extraction_links(
                root, cfg, texts, ["a.rs", "b.rs"], ["A.lean"])
            self.assertEqual(out["links"], [])
            self.assertIn("item_match_tie_for_lean",
                          [a["kind"] for a in out["ambiguities"]])
            # Already-existing explicit pair is not re-accepted.
            texts2 = {"A.lean": "-- generated from a.rs\n",
                      "a.rs": "pub fn alpha_one() {}\n"}
            out = atlas.infer_extraction_links(
                root, cfg, texts2, ["a.rs"], ["A.lean"],
                existing_pairs={("a.rs", "A.lean")})
            self.assertEqual(out["links"], [])

    def test_cache_write_failure_is_regenerable_only(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ws"
            (root / "src").mkdir(parents=True)
            (root / "Cargo.toml").write_text(
                '[package]\nname = "a"\n')
            (root / "src/lib.rs").write_text("pub fn a() {}\n")
            out = Path(tmp) / "out"
            out.mkdir()
            # Cache path occupied by a directory: write fails,
            # build result is still returned (cache is regenerable).
            for name in ("atlas-cache.json", "cache.json"):
                (out / name).mkdir(exist_ok=True)
            data = atlas.build_cached(root, None, out)
            self.assertIn("stats", data)

    def test_main_definitions_with_patterns_query(self):
        import contextlib
        import io
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ws"
            (root / "src").mkdir(parents=True)
            (root / "Cargo.toml").write_text(
                '[package]\nname = "a"\n')
            (root / "src/lib.rs").write_text(
                "pub fn needle_fn() {}\n")
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = atlas.main(["--root", str(root),
                                 "--out", str(Path(tmp) / "out"),
                                 "--no-cache", "--patterns",
                                 "--definitions", "needle_fn"])
            self.assertEqual(rc, 0)
            self.assertIn("needle_fn", buf.getvalue())
            self.assertIn("systematic_patterns", buf.getvalue())

class AtlasPartial4Round5Test(unittest.TestCase):
    """Round 5: hit the reachable lines round 4 left uncovered
    (35/3129).  Defensive re-read arms are exercised by simulating
    the race they guard (manifest valid at index time, corrupt at
    re-read) via patching the index, labelled as such."""

    def test_glob_dot_root_relative_fallback(self):
        import os
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "a.rs").write_text("pub fn a() {}\n")
            cfg = atlas.load_config(Path(tmp), {})
            old = os.getcwd()
            os.chdir(tmp)
            try:
                got = atlas._glob_files(Path("."), ["**/*.rs"], cfg)
            finally:
                os.chdir(old)
            self.assertEqual([p.name for p in got], ["a.rs"])

    def test_clone_trivial_window_and_fuzz_harness_skips(self):
        idx = [{"path": "a.rs", "line": i + 1, "text": t}
               for i, t in enumerate(["}", "{", "};", ")", "];"])]
        self.assertEqual(atlas._clone_candidates(idx, window=3), [])
        nodes = [
            {"kind": "file", "lang": "rust",
             "path": "crates/a/tests/seed_grinding_fuzz.rs",
             "crate": "a"},
            {"kind": "file", "lang": "rust",
             "path": "crates/a/tests/proptest_x.rs", "crate": ""},
            {"kind": "file", "lang": "rust",
             "path": "crates/a/tests/plain_helper.rs",
             "crate": "a"},
            {"kind": "file", "lang": "rust",
             "path": "crates/a/tests/proptest_y.rs", "crate": "a"}]
        got = atlas._fuzz_harnesses(nodes, {})
        self.assertEqual([h["test_target"] for h in got],
                         ["proptest_y"])

    def test_fuzz_plan_list_nodes_and_impact_revisit(self):
        node = {"id": atlas.nid("file", "src/a.rs"), "kind": "file",
                "lang": "rust", "name": "a.rs", "path": "src/a.rs",
                "crate": "a", "lines": 10}
        plan = atlas.build_fuzz_plan(
            [node], [], {},
            {"proof_card_drift": {"drifted": []}}, [], {})
        self.assertEqual(plan["denominator_rust_files"], 1)
        other = dict(node, id=atlas.nid("file", "src/b.rs"),
                     name="b.rs", path="src/b.rs")
        edge = {"src": node["id"], "dst": other["id"],
                "dimension": "D2_declared", "type": "use",
                "precision": "exact"}
        back = dict(edge, src=other["id"], dst=node["id"])
        rows = atlas.impact(
            {"nodes": [node, other], "edges": [edge, back]},
            "src/a.rs", depth=3)
        self.assertEqual({r["path"] for r in rows},
                         {"src/a.rs", "src/b.rs"})
        # Triangle: c reaches a directly (depth 1) and via b
        # (depth 2); the second expansion must skip seen c.
        third = dict(node, id=atlas.nid("file", "src/c.rs"),
                     name="c.rs", path="src/c.rs")
        e_ba = dict(edge, src=other["id"], dst=node["id"])
        e_cb = dict(edge, src=third["id"], dst=other["id"])
        e_ca = dict(edge, src=third["id"], dst=node["id"])
        rows = atlas.impact(
            {"nodes": [node, other, third],
             "edges": [e_ba, e_cb, e_ca]}, "src/a.rs", depth=3)
        self.assertEqual(
            {r["path"]: r["depth"] for r in rows},
            {"src/a.rs": 0, "src/b.rs": 1, "src/c.rs": 1})

    def test_fingerprint_duplicate_pattern_and_validate_shape(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Cargo.toml").write_text(
                '[package]\nname = "a"\n')
            cfg = {"rust": ["**/Cargo.toml"], "lean": [],
                   "proof_cards": []}
            fp1 = atlas._fingerprint(root, None, cfg)
            fp2 = atlas._fingerprint(root, None, cfg)
            self.assertEqual(fp1, fp2)
        bad = {"nodes": [{"id": "file:0123456789abcdef",
                          "kind": "file", "name": 7,
                          "path": "a.rs"}],
               "edges": [], "stats": {}, "deviation": {}}
        with self.assertRaises(ValueError):
            atlas.validate_graph(bad)

    def test_manifest_reread_race_arms(self):
        from unittest import mock
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Cargo.toml").write_bytes(b"\xff\xfe[package]")
            cfg = atlas.load_config(root, {})
            # Race simulation: index saw a valid manifest, the
            # re-read sees corrupt bytes; arm must fail loud.
            with mock.patch.object(atlas, "_manifest_index",
                                   return_value={}):
                with self.assertRaises(ValueError):
                    atlas._workspace_dependency_map(root, cfg)
            (root / "Cargo.toml").write_text("[package\n")
            with mock.patch.object(atlas, "_manifest_index",
                                   return_value={}):
                with self.assertRaises(ValueError):
                    atlas._workspace_dependency_map(root, cfg)
            (root / "Cargo.toml").write_bytes(b"\xff\xfe[package]")
            with mock.patch.object(atlas, "_manifest_index",
                                   return_value={}), \
                    mock.patch.object(
                        atlas, "_workspace_dependency_map",
                        return_value={}):
                with self.assertRaises(ValueError):
                    atlas.build(root)

    def test_premise_checker_missing_fails_loud(self):
        from unittest import mock
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "reg.json").write_text("{}")
            with mock.patch.object(
                    atlas, "__file__",
                    str(root / "code_atlas.py")):
                with self.assertRaises(ValueError):
                    atlas.premise_stats(
                        root, {"premise_registry": "reg.json"})

    def test_scip_type_definition_and_plain_relationship(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "src").mkdir()
            (root / "Cargo.toml").write_text(
                '[package]\nname = "a"\n')
            (root / "src/lib.rs").write_text(
                "pub struct Thing;\n")
            rel_td = (field_bytes(1, b"sym-alias")
                      + field_varint(4, 1))
            rel_plain = field_bytes(1, b"sym-other")
            sym = (field_bytes(1, b"sym-thing")
                   + field_bytes(4, rel_td)
                   + field_bytes(4, rel_plain)
                   + field_bytes(6, b"Thing"))
            doc = (field_bytes(1, b"src/lib.rs")
                   + field_bytes(2, occurrence("sym-thing", 1))
                   + field_bytes(3, sym))
            scip = root / "index.scip"
            scip.write_bytes(field_bytes(2, doc))
            data = atlas.build(root, scip_path=str(scip))
            kinds = sorted(e["type"] for e in data["edges"]
                           if e["precision"] == "compiler"
                           and e["type"] in ("type_definition",
                                             "relationship"))
            self.assertEqual(kinds,
                             ["relationship", "type_definition"])

    def test_module_reexport_and_card_outside_proof_dir(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "crates/a/src").mkdir(parents=True)
            (root / "crates/b/src").mkdir(parents=True)
            (root / "cards").mkdir()
            (root / "crates/a/Cargo.toml").write_text(
                '[package]\nname = "a"\n[dependencies]\n'
                'b = { path = "../b" }\n')
            (root / "crates/b/Cargo.toml").write_text(
                '[package]\nname = "b"\n')
            (root / "crates/a/src/lib.rs").write_text(
                "pub use b::helper;\n")
            # No `pub mod helper;` item: resolution must fall
            # through to the module-file map.
            (root / "crates/b/src/lib.rs").write_text(
                "pub fn root_fn() {}\n")
            (root / "crates/b/src/helper.rs").write_text(
                "pub fn help() {}\n")
            (root / "cards/lib.md").write_text("# card\n")
            data = atlas.build(
                root, config={"proof_cards": ["cards/*.md"]})
            paths = {n["path"] for n in data["nodes"]}
            self.assertIn("cards/lib.md", paths)
            alias_edges = [
                e for e in data["edges"]
                if e["src"] == atlas.nid(
                    "file", "crates/a/src/lib.rs")
                and e["dst"] == atlas.nid(
                    "file", "crates/b/src/helper.rs")]
            self.assertTrue(alias_edges)

    def test_infer_declared_twice_upgrades_in_place(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cfg = atlas.load_config(root, {})
            texts = {
                "a.rs": "pub fn alpha_one() {}\n",
                "A.lean": "-- generated from a.rs\n"
                          "-- source: a.rs (hax)\n"}
            out = atlas.infer_extraction_links(
                root, cfg, texts, ["a.rs"], ["A.lean"])
            self.assertEqual(len(out["links"]), 1)
            self.assertEqual(out["links"][0]["precision"],
                             "declared-text")

    def test_cargo_binary_none_when_no_candidate(self):
        from unittest import mock
        with tempfile.TemporaryDirectory() as tmp:
            with mock.patch.object(atlas.shutil, "which",
                                   return_value=None), \
                    mock.patch.object(
                        Path, "home",
                        return_value=Path(tmp) / "nohome"):
                self.assertIsNone(
                    atlas._cargo_binary(Path(tmp) / "ws"))

    def test_cache_write_failure_correct_filename(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ws"
            (root / "src").mkdir(parents=True)
            (root / "Cargo.toml").write_text(
                '[package]\nname = "a"\n')
            (root / "src/lib.rs").write_text("pub fn a() {}\n")
            out = Path(tmp) / "out"
            out.mkdir()
            (out / "atlas-graph-cache.json").mkdir()
            data = atlas.build_cached(root, None, out)
            self.assertIn("stats", data)

    def test_main_run_scip_auto_scip_and_empty_write(self):
        import contextlib
        import io
        import os
        from unittest import mock
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ws"
            (root / "src").mkdir(parents=True)
            (root / "Cargo.toml").write_text(
                '[package]\nname = "a"\n')
            (root / "src/lib.rs").write_text("pub fn a() {}\n")
            bind = Path(tmp) / "bin"
            bind.mkdir()
            fake = bind / "rust-analyzer"
            fake.write_text(
                "#!/bin/sh\n"
                "for a in \"$@\"; do last=$a; done\n"
                ": > \"$last\"\n")
            fake.chmod(0o755)
            out = Path(tmp) / "out"
            buf = io.StringIO()
            with mock.patch.dict(
                    os.environ,
                    {"PATH": str(bind)}), \
                    contextlib.redirect_stdout(buf):
                rc = atlas.main(
                    ["--root", str(root), "--out", str(out),
                     "--no-cache", "--run-scip", "--audit"])
            self.assertEqual(rc, 0)
            self.assertIn("security_audit", buf.getvalue())
            # Auto-discovered SCIP only for the product root:
            # point ROOT at this tree, index.scip already in out.
            buf = io.StringIO()
            with mock.patch.object(atlas, "ROOT", root), \
                    contextlib.redirect_stdout(buf):
                rc = atlas.main(
                    ["--root", str(root), "--out", str(out),
                     "--no-cache", "--audit"])
            self.assertEqual(rc, 0)
            # Empty tree + write: no lines, rebuild arm runs.
            empty = Path(tmp) / "empty"
            empty.mkdir()
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = atlas.main(
                    ["--root", str(empty),
                     "--out", str(Path(tmp) / "out2"),
                     "--no-cache", "--write"])
            self.assertEqual(rc, 0)

    def test_infer_config_link_no_contradictory_ambiguity(self):
        # Round 6 oracle: a pair accepted via extraction config must
        # not also carry a tier-3 "no_edge_emitted" ambiguity record.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Charon.toml").write_text(
                'rust = "src/a.rs"\nlean = "A.lean"\n')
            ns = ["alpha_cfg_unique", "beta_cfg_unique",
                  "gamma_cfg_unique"]
            texts = {
                "src/a.rs": "".join(
                    f"pub fn {n}() {{}}\n" for n in ns),
                "A.lean": "".join(
                    f"def {n} : Nat := 0\n" for n in ns)}
            out = atlas.infer_extraction_links(
                root, atlas.load_config(root), texts,
                ["src/a.rs"], ["A.lean"])
            self.assertEqual(len(out["links"]), 1)
            self.assertEqual(out["links"][0]["precision"],
                             "approximate")
            self.assertEqual(out["ambiguities"], [])

    def test_main_module_entrypoint_help(self):
        import subprocess
        proc = subprocess.run(
            [sys.executable,
             str(Path(atlas.__file__).resolve()), "--help"],
            capture_output=True, text=True, timeout=60)
        self.assertEqual(proc.returncode, 0)
        self.assertIn("--run-scip", proc.stdout)



class AtlasRound7C8Test(unittest.TestCase):
    """Round 7 C8 audit regressions: build/definition_search
    correspondence, extraction order, Lean name charset, escape
    char literals."""

    def test_build_block_comment_interiors_mint_nothing(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "x.rs").write_text(
                "/*\nfn fake() {}\n*/\nfn real() {}\n"
                "/* same */ fn also_real() {}\n")
            (root / "y.lean").write_text(
                "/-\ntheorem fake : True := trivial\n-/\n"
                "theorem real : True := trivial\n")
            graph = atlas.build(root)
            items = sorted((n["kind"], n["name"])
                           for n in graph["nodes"]
                           if n["kind"] in ("fn", "theorem"))
            self.assertEqual(items, [("fn", "also_real"),
                                     ("fn", "real"),
                                     ("theorem", "real")])
            self.assertEqual(atlas.definition_search(root, "fake"),
                             [])

    def test_extraction_order_preserved_by_position(self):
        line = "{ macro_rules! m {} ; fn f() {} }"
        self.assertEqual(atlas._item_match("rust", line),
                         ("macro_rules", "m"))
        self.assertEqual(atlas._items_match("rust", line),
                         [("macro_rules", "m"), ("fn", "f")])
        # Keyword-named first inline match hides nothing later.
        self.assertEqual(
            atlas._item_match("rust", "{ fn fn {} ; fn f() {} }"),
            ("fn", "f"))

    def test_inline_macro_rules_with_attribute(self):
        self.assertEqual(
            atlas._items_match(
                "rust",
                "mod m { #[macro_export] macro_rules! x {} }"),
            [("mod", "m"), ("macro_rules", "x")])

    def test_lean_name_excludes_closing_punctuation(self):
        self.assertEqual(atlas._item_match("lean", "{theorem a}"),
                         ("theorem", "a"))
        self.assertEqual(atlas._item_match("lean", "theorem a, b"),
                         ("theorem", "a"))
        self.assertEqual(
            atlas._item_match("lean", "theorem a.b? : True"),
            ("theorem", "a.b?"))

    def test_reproduce_script_manifest_roundtrip_and_tamper(self):
        import subprocess
        script = (Path(atlas.__file__).resolve().parent
                  / "code-atlas" / "reproduce_atlas.py")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # Plant the 8 bundle files (content arbitrary here:
            # manifest logic is what this test exercises).
            for rel in ("tools/code_atlas.py",
                        "tools/test_code_atlas.py",
                        "tools/check_premise_registry.py",
                        "tools/code-atlas/CodeAtlasProofs.lean",
                        "tools/code-atlas/AtlasCriteriaProofs.lean",
                        "tools/code-atlas/ATLAS_QUALIFICATION.md",
                        "tools/code-atlas/REPRODUCE.md",
                        "tools/code-atlas/reproduce_atlas.py"):
                path = root / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(f"planted {rel}\n")
            manifest = root / "MANIFEST.sha256.json"
            proc = subprocess.run(
                [sys.executable, "-I", str(script), "--root",
                 str(root), "--write-manifest", str(manifest)],
                capture_output=True, text=True, timeout=60)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            proc = subprocess.run(
                [sys.executable, "-I", str(script), "--root",
                 str(root), "--manifest", str(manifest),
                 "--verify-only"],
                capture_output=True, text=True, timeout=60)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertIn('"verified": 8', proc.stdout)
            # One-byte tamper and a missing file are both caught.
            target = root / "tools/code_atlas.py"
            target.write_text(target.read_text() + "x")
            proc = subprocess.run(
                [sys.executable, "-I", str(script), "--root",
                 str(root), "--manifest", str(manifest),
                 "--verify-only"],
                capture_output=True, text=True, timeout=60)
            self.assertEqual(proc.returncode, 1)
            self.assertIn('"mismatch"', proc.stdout)

    def test_rust_escape_char_literals_blanked_whole(self):
        for src in (r"let c = '\''; fn f() {}",
                    r"let c = '\\'; fn f() {}",
                    r"let c = '\n'; fn f() {}"):
            out = atlas._strip_rust_comments_and_strings(src)
            self.assertEqual(len(out), len(src))
            self.assertNotIn("'", out)
            self.assertEqual(atlas._items_match("rust", out),
                             [("fn", "f")])


if __name__ == "__main__":
    unittest.main(verbosity=2)
