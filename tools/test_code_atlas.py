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


if __name__ == "__main__":
    unittest.main(verbosity=2)
