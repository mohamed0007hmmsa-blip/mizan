/-
Atlas self-binding, model level only. Plain Lean, no Mathlib.
Generated deterministically by the product gate
`cargo run --locked -p mizan-gates-a --bin check_atlas_selfbind -- --write`
and verified byte-for-byte by the same gate without `--write`
(wired in CI traceability). Toolchain: leanprover/lean4:v4.36.0.

Denominator, declared (38 named segments, locked 2026-12-30,
denominator lock v3 CI-repair expansion, obligations lock v4): the 35 segments of crate mizan-atlas-tools in
proof-map/proof-map.json, the two reproduce_atlas segments in
mizan-small-tools (items 36-37), and the gate segment
crates/mizan-gates-a/src/bin/check_atlas_selfbind.rs itself
(item 38 of 38), bound to the same standard. Declared residual:
the 13 other mizan-gates-a segments enumerated in the registry
outside_denominator list, and every segment of every other
crate, are outside this denominator by declaration.

Valid = source fingerprint, theorem name, extracted-item list,
explanation item list, fn/item counts and proof-map Lean link all
agree, every contract field is non-empty, and the segment carries
at least one registered behavioral obligation. Valid does NOT
imply Rust code correctness, does NOT imply Rust = Lean execution
equivalence, does NOT imply the explanation text is true, and
does NOT imply the registered obligations pass when executed;
all four refutations are proved below. This file alone still
cannot detect a coordinated rewrite of every bound artifact
(`coordinated_rewrite_rebinds`): detection comes from the local
append-only hash-chain anchor in proof-map/atlas-anchor.json,
outside the regeneration path, and only while that anchor file
is intact; external publication of an anchor root is a pending
decision for Mohamed, no key generated in his identity.

Explicit external assumptions (not proved in this file): SHA-256
collision resistance; the checker binary and its declared syntactic
extraction scope; the Lean kernel/toolchain; the truth of the
proof-map capability/gap classification text, which is bound as
declared text, not proved; an honest CI/runner actually executing
the gate. Every theorem below carries its hypotheses in its
statement; no empirical axiom is declared or used.
-/

set_option maxRecDepth 100000

structure Binding where
  segment : String
  source : String
  sha256 : String
  cardSha256 : String
  level : String
  theoremName : String
  items : List String
  explanationItems : List String
  fnCount : Nat
  itemCount : Nat
  proofMapLean : List String
  pre : String
  post : String
  effects : String
  panic : String
  gap : String
  contractSha256 : String
  obligationCount : Nat
deriving DecidableEq, Repr

def Valid (b : Binding) (expectedSha expectedTheorem : String)
    (expectedFn expectedItems : Nat) : Prop :=
  b.sha256 = expectedSha ∧
  b.theoremName = expectedTheorem ∧
  b.items = b.explanationItems ∧
  b.fnCount = expectedFn ∧
  b.itemCount = expectedItems ∧
  "AtlasSelfBind.lean" ∈ b.proofMapLean ∧
  b.pre ≠ "" ∧ b.post ≠ "" ∧ b.effects ≠ "" ∧ b.panic ≠ "" ∧
  b.gap ≠ "" ∧ b.level ≠ "" ∧ b.obligationCount ≠ 0

theorem tamper_hash_invalid (b : Binding) (s t : String) (f i : Nat)
    (h : b.sha256 ≠ s) : ¬ Valid b s t f i := fun hv => h hv.1

theorem borrowed_theorem_invalid (b : Binding) (s t : String) (f i : Nat)
    (h : b.theoremName ≠ t) : ¬ Valid b s t f i := fun hv => h hv.2.1

theorem missing_item_invalid (b : Binding) (s t x : String) (f i : Nat)
    (hx : x ∈ b.items) (hm : x ∉ b.explanationItems) :
    ¬ Valid b s t f i := fun hv => hm (hv.2.2.1 ▸ hx)

theorem extra_explanation_item_invalid (b : Binding) (s t x : String)
    (f i : Nat) (hx : x ∈ b.explanationItems) (hm : x ∉ b.items) :
    ¬ Valid b s t f i := fun hv => hm (hv.2.2.1 ▸ hx)

theorem empty_pre_invalid (b : Binding) (s t : String) (f i : Nat)
    (h : b.pre = "") : ¬ Valid b s t f i := fun hv => hv.2.2.2.2.2.2.1 h

theorem empty_post_invalid (b : Binding) (s t : String) (f i : Nat)
    (h : b.post = "") : ¬ Valid b s t f i := fun hv => hv.2.2.2.2.2.2.2.1 h

theorem empty_effects_invalid (b : Binding) (s t : String) (f i : Nat)
    (h : b.effects = "") : ¬ Valid b s t f i :=
  fun hv => hv.2.2.2.2.2.2.2.2.1 h

theorem empty_panic_invalid (b : Binding) (s t : String) (f i : Nat)
    (h : b.panic = "") : ¬ Valid b s t f i :=
  fun hv => hv.2.2.2.2.2.2.2.2.2.1 h

theorem empty_gap_invalid (b : Binding) (s t : String) (f i : Nat)
    (h : b.gap = "") : ¬ Valid b s t f i :=
  fun hv => hv.2.2.2.2.2.2.2.2.2.2.1 h

theorem fn_count_mismatch_invalid (b : Binding) (s t : String) (f i : Nat)
    (h : b.fnCount ≠ f) : ¬ Valid b s t f i := fun hv => h hv.2.2.2.1

theorem item_count_mismatch_invalid (b : Binding) (s t : String) (f i : Nat)
    (h : b.itemCount ≠ i) : ¬ Valid b s t f i := fun hv => h hv.2.2.2.2.1

theorem unbound_proof_map_invalid (b : Binding) (s t : String) (f i : Nat)
    (h : "AtlasSelfBind.lean" ∉ b.proofMapLean) :
    ¬ Valid b s t f i := fun hv => h hv.2.2.2.2.2.1

theorem obligation_count_zero_invalid (b : Binding) (s t : String)
    (f i : Nat) (h : b.obligationCount = 0) : ¬ Valid b s t f i :=
  fun hv => hv.2.2.2.2.2.2.2.2.2.2.2.2 h

/-- Refutation of any anchor reading of this file alone: rewriting
the bound fingerprint (and the expected value with it) rebinds.
Detection of a coordinated rewrite needs the anchor chain outside
the regenerated bound set, and external publication beyond that. -/
theorem coordinated_rewrite_rebinds (b : Binding) (s s' t : String)
    (f i : Nat) (h : Valid b s t f i) :
    Valid { b with sha256 := s' } s' t f i :=
  ⟨rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
   h.2.2.2.2.2.2⟩

def binding_src_argparse : Binding where
  segment := "src_argparse"
  source := "crates/mizan-atlas-tools/src/argparse.rs"
  sha256 := "5ed0da3d54a6ce75394b7fdca95bbd706cd27319fdd77547b2ba012ed0f6c4f6"
  cardSha256 := "b3b6ec5f20822d528ec005c6617433e78f4ad8a1745c564d6c2338efe138c80e"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_argparse_valid"
  items := ["enum:Kind", "struct:Spec", "struct:Args", "fn:flag", "fn:get", "fn:get_int", "fn:fail", "fn:parse", "fn:is_negative_number", "fn:parse_py_int"]
  explanationItems := ["enum:Kind", "struct:Spec", "struct:Args", "fn:flag", "fn:get", "fn:get_int", "fn:fail", "fn:parse", "fn:is_negative_number", "fn:parse_py_int"]
  fnCount := 7
  itemCount := 10
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Rust conversion of atlas_remote_diff, gen_code_map, code_atlas core subset; differential-tested vs Python original"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 0, std::process/process:: = 8, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 0, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only, shared Python-semantics helpers duplicated across tool crates pending dedup; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "bc63b9c869f312a9ebd3ade44d730e2d16ec47f5bb97093c2c1be6f27c7b7d06"
  obligationCount := 5

theorem atlas_selfbind_src_argparse_valid :
    Valid binding_src_argparse "5ed0da3d54a6ce75394b7fdca95bbd706cd27319fdd77547b2ba012ed0f6c4f6" "atlas_selfbind_src_argparse_valid" 7 10 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_atlas_contract : Binding where
  segment := "src_atlas_contract"
  source := "crates/mizan-atlas-tools/src/atlas_contract.rs"
  sha256 := "62826678236349e605a90bd2b4061c5ab8dbb1f4f512e09b04b3441d997bef90"
  cardSha256 := "f5f71e56793c82baf2d6f1d892ef37f88de27642e9f1ff796f60a007e28ca11c"
  level := "empirical-only"
  theoremName := "atlas_selfbind_src_atlas_contract_valid"
  items := ["const:RECORD_VERSION", "const:HASH_ALGO", "const:MAX_DOMAIN_INPUTS", "const:MAX_INSTRS", "const:MAX_CHECK_WORK", "enum:LinkStatus", "fn:text", "enum:CmpOp", "fn:text", "fn:apply", "enum:Term", "fn:text", "fn:value", "struct:Clause", "fn:new", "fn:text", "fn:holds", "fn:mentions_result", "fn:is_tautology", "fn:is_semantic_tautology", "enum:Effects", "fn:text", "fn:opcode", "fn:from_opcode", "enum:PanicMode", "fn:text", "fn:opcode", "fn:from_opcode", "enum:OverflowMode", "fn:text", "fn:opcode", "fn:from_opcode", "struct:Contract", "fn:canonical_text", "enum:Operand", "enum:IrOp", "fn:opcode", "fn:from_opcode", "struct:Instr", "struct:IrProgram", "fn:canonical_text", "fn:operand", "struct:SegmentRecord", "struct:CheckReport", "fn:push_field", "fn:compute_binding", "fn:required_facts", "fn:encode_operand", "fn:encode_bytes", "struct:Decoded", "fn:decode_operand", "fn:decode_bytes", "fn:check_ir_well_formed", "fn:eval_ir", "fn:operand_value", "fn:arith", "fn:build_record", "fn:rebind", "fn:verify", "enum:Obligation", "fn:clause_subset", "fn:ensures_vacuous_shape", "fn:requires_provably_unsat", "fn:obligations_on_change", "mod:tests", "fn:clamp_record", "fn:mul_add_record", "fn:guarded_record", "fn:saturating_record", "fn:honest_records_pass_with_exact_counts", "fn:naive_accept", "fn:semantic_attacks", "fn:planted_semantic_attacks_rejected", "fn:explanation_and_binding_attacks_rejected", "fn:every_single_byte_flip_rejected_even_rebound", "fn:obligations_are_directional", "fn:semantic_tautology_and_fake_link_claims_rejected", "fn:obligations_cover_format_load_and_vacuity_and_encode_refuses", "fn:domain_relative_acceptance_is_declared"]
  explanationItems := ["const:RECORD_VERSION", "const:HASH_ALGO", "const:MAX_DOMAIN_INPUTS", "const:MAX_INSTRS", "const:MAX_CHECK_WORK", "enum:LinkStatus", "fn:text", "enum:CmpOp", "fn:text", "fn:apply", "enum:Term", "fn:text", "fn:value", "struct:Clause", "fn:new", "fn:text", "fn:holds", "fn:mentions_result", "fn:is_tautology", "fn:is_semantic_tautology", "enum:Effects", "fn:text", "fn:opcode", "fn:from_opcode", "enum:PanicMode", "fn:text", "fn:opcode", "fn:from_opcode", "enum:OverflowMode", "fn:text", "fn:opcode", "fn:from_opcode", "struct:Contract", "fn:canonical_text", "enum:Operand", "enum:IrOp", "fn:opcode", "fn:from_opcode", "struct:Instr", "struct:IrProgram", "fn:canonical_text", "fn:operand", "struct:SegmentRecord", "struct:CheckReport", "fn:push_field", "fn:compute_binding", "fn:required_facts", "fn:encode_operand", "fn:encode_bytes", "struct:Decoded", "fn:decode_operand", "fn:decode_bytes", "fn:check_ir_well_formed", "fn:eval_ir", "fn:operand_value", "fn:arith", "fn:build_record", "fn:rebind", "fn:verify", "enum:Obligation", "fn:clause_subset", "fn:ensures_vacuous_shape", "fn:requires_provably_unsat", "fn:obligations_on_change", "mod:tests", "fn:clamp_record", "fn:mul_add_record", "fn:guarded_record", "fn:saturating_record", "fn:honest_records_pass_with_exact_counts", "fn:naive_accept", "fn:semantic_attacks", "fn:planted_semantic_attacks_rejected", "fn:explanation_and_binding_attacks_rejected", "fn:every_single_byte_flip_rejected_even_rebound", "fn:obligations_are_directional", "fn:semantic_tautology_and_fake_link_claims_rejected", "fn:obligations_cover_format_load_and_vacuity_and_encode_refuses", "fn:domain_relative_acceptance_is_declared"]
  fnCount := 57
  itemCount := 79
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Atlas contract checker kernel: requires/ensures/effects/panics/overflow contract, directional proof obligations on change, strict canonical bytecode decode and exhaustive declared-domain validation, 7-field segment binding (code, contract, IR, bytes, proof, explanation, target/flags); planted attacks rejected in inline tests"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 0, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 0, .expect( = 16, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "Bytes are canonical Atlas bytecode, not x86-64 machine code; no rustc/LLVM correctness, no Rust-source extraction, kernel not Lean-proven in product, not wired into code_atlas segment verification; acceptance is exact only on the declared finite domain; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "145271870bfa0c2a6978c99253b4fd1b08c0ac470aeac7978598a1b214056ff6"
  obligationCount := 14

theorem atlas_selfbind_src_atlas_contract_valid :
    Valid binding_src_atlas_contract "62826678236349e605a90bd2b4061c5ab8dbb1f4f512e09b04b3441d997bef90" "atlas_selfbind_src_atlas_contract_valid" 57 79 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_atlas_gate : Binding where
  segment := "src_atlas_gate"
  source := "crates/mizan-atlas-tools/src/atlas_gate.rs"
  sha256 := "bc0898642666ff423a84d7fdb8aac5c0718d48aa9b8139615d8d8606471dad48"
  cardSha256 := "b5264121072ccf5577af92db13cfe325a82075454612bce4a6934a40960ecd46"
  level := "empirical-only"
  theoremName := "atlas_selfbind_src_atlas_gate_valid"
  items := ["const:ALLOWED_AXIOMS", "enum:SandboxState", "struct:GateEvidence", "struct:GateVerdict", "fn:unhex", "fn:textual_defaults", "fn:textual_field_default", "fn:raw_string_end", "fn:sorry_atoms", "struct:FieldFact", "fn:evaluate_gate", "struct:SegmentContent", "struct:BindingRecord", "fn:push_field", "fn:binding_hash", "fn:make_binding_record", "fn:registry_root_hash", "struct:RegistryReport", "fn:is_clean", "fn:is_anchored_clean", "fn:valid_segment_id", "fn:valid_sha256", "fn:verify_registry", "mod:tests", "fn:hex", "fn:honest_evidence", "fn:honest_gate_evidence_accepts", "fn:gate_attacks_all_refuse", "fn:textual_extraction_matches_prototype_cases", "fn:content", "fn:registry_fixture", "fn:honest_registry_verifies_anchored", "fn:registry_attacks_all_detected", "fn:rewrite_all_needs_anchor_and_says_so"]
  explanationItems := ["const:ALLOWED_AXIOMS", "enum:SandboxState", "struct:GateEvidence", "struct:GateVerdict", "fn:unhex", "fn:textual_defaults", "fn:textual_field_default", "fn:raw_string_end", "fn:sorry_atoms", "struct:FieldFact", "fn:evaluate_gate", "struct:SegmentContent", "struct:BindingRecord", "fn:push_field", "fn:binding_hash", "fn:make_binding_record", "fn:registry_root_hash", "struct:RegistryReport", "fn:is_clean", "fn:is_anchored_clean", "fn:valid_segment_id", "fn:valid_sha256", "fn:verify_registry", "mod:tests", "fn:hex", "fn:honest_evidence", "fn:honest_gate_evidence_accepts", "fn:gate_attacks_all_refuse", "fn:textual_extraction_matches_prototype_cases", "fn:content", "fn:registry_fixture", "fn:honest_registry_verifies_anchored", "fn:registry_attacks_all_detected", "fn:rewrite_all_needs_anchor_and_says_so"]
  fnCount := 25
  itemCount := 34
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Atlas registration-gate decision layer (v3 mandatory layers plus v4 exact-default, orphan, autoParam-elaboration and sorry-atom residuals, fail-closed on missing or malformed evidence) and triple-binding self-registry with no Atlas exemption; planted gate and registry attacks refused in inline tests"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 0, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 0, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "Decision and registry layer only: no Lean execution, sandboxed compile/checker/kernel-recheck runner and checker build not wired in product, honest cost on real segments unmeasured, registry root anchor outside the registry still pending; no Lean theorem claim for this segment; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "fa08dbd3471ec404127c68a72888b9f52db536a160890e7d497767435ddb78d1"
  obligationCount := 10

theorem atlas_selfbind_src_atlas_gate_valid :
    Valid binding_src_atlas_gate "bc0898642666ff423a84d7fdb8aac5c0718d48aa9b8139615d8d8606471dad48" "atlas_selfbind_src_atlas_gate_valid" 25 34 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_atlas_graph : Binding where
  segment := "src_atlas_graph"
  source := "crates/mizan-atlas-tools/src/atlas_graph.rs"
  sha256 := "df3b6360b27871045902b8f9baa8a7d4161c70e2b908ea5c6a20cae53edbd6f7"
  cardSha256 := "0d3476e13672dc63d095a8b173b9e9f6f22175748671ce2de610b871659450b9"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_atlas_graph_valid"
  items := ["const:ATLAS_SCHEMA_VERSION", "fn:py_is_space", "fn:py_strip", "fn:py_is_decimal_digit", "fn:is_word", "fn:char_prefix", "fn:char_len", "fn:py_round", "fn:py_round_int", "fn:py_path_str", "fn:py_join_str", "fn:parent_str", "fn:name_str", "fn:stem_str", "fn:resolve_lexical", "fn:os_err", "fn:read_bytes", "fn:decode_lossy", "fn:key", "static:NID_REGISTRY", "static:NID_CACHE", "fn:nid", "fn:is_local_symbol", "fn:target_root", "fn:symbol_node_id", "enum:Raw", "fn:type_name", "fn:from_toml", "fn:from_json", "fn:get", "fn:as_table", "fn:truthy", "struct:Config", "fn:defaults", "fn:to_value", "const:CONFIG_KEYS", "fn:config_type_ok", "fn:load_config", "fn:read_text", "fn:excluded", "fn:glob_files_checked", "fn:parse_toml_raw", "fn:manifest_package", "fn:manifest_index", "fn:crate_for_rel", "struct:CargoDep", "fn:record_deps", "fn:parse_cargo_dependencies_detailed", "fn:workspace_dependency_map", "fn:raw_str", "fn:module_parts", "fn:expand_use_tree", "fn:resolve_item_path", "fn:chars_of", "fn:word_at", "fn:skip_py_ws", "fn:lean_gap_search", "fn:rust_unsafe_search", "fn:lean_axiom_search", "fn:use_line_match", "fn:module_decl_match", "fn:use_statements", "fn:ident_at", "fn:path_at", "fn:qualified_paths", "fn:call_paths", "fn:alias_occurrences", "fn:token_findall", "fn:lean_imports", "fn:proof_negation_search", "fn:proof_label_match", "fn:exact_name_mentions", "fn:markdown_lean_links", "fn:backtick_lean_item", "fn:parse_proof_links", "fn:recorded_hashes", "fn:path_candidates", "struct:LineEntry", "fn:to_value", "fn:clone_candidates", "const:ROLE_DEFINITION", "const:ROLE_IMPORT", "fn:varint", "enum:FieldValue", "fn:fields", "fn:packed_ints", "fn:decode_strict_utf8", "struct:ScipOccurrence", "struct:ScipRelationship", "struct:ScipSymbolInfo", "struct:ScipDocument", "fn:parse_scip", "fn:parse_scip_metadata", "fn:gap_signals", "fn:sccs", "fn:vstr", "fn:vint", "fn:obj_set", "fn:str_list", "fn:sorted_counter_value", "const:EXTRACTION_TOOLS", "const:GENERIC_ITEM_NAMES", "fn:norm_item_name", "fn:declared_item_names", "fn:extraction_fingerprints", "fn:resolve_unique_path", "fn:toml_strings", "struct:ExtractionResult", "fn:infer_extraction_links", "fn:unique_best", "fn:load_audit_baseline", "fn:audit_baseline_document", "fn:linked_rust_lean_pairs", "fn:build_security_audit", "const:SUGGESTION_GATES", "fn:build_suggestions", "const:FUZZ_HARNESS_TOKENS", "const:FUZZ_EXCLUDED_TOKENS", "const:FUZZ_GATES", "fn:fuzz_harnesses", "fn:stem_tokens", "fn:harness_overlap", "fn:harness_for", "fn:build_fuzz_plan", "fn:relative_score", "fn:deviation_report", "fn:validate_graph", "fn:premise_stats", "struct:NodeStore", "fn:new", "fn:set", "fn:setdefault", "fn:contains", "fn:get", "fn:add_edge", "fn:build", "fn:bump_ref", "fn:bump_seen"]
  explanationItems := ["const:ATLAS_SCHEMA_VERSION", "fn:py_is_space", "fn:py_strip", "fn:py_is_decimal_digit", "fn:is_word", "fn:char_prefix", "fn:char_len", "fn:py_round", "fn:py_round_int", "fn:py_path_str", "fn:py_join_str", "fn:parent_str", "fn:name_str", "fn:stem_str", "fn:resolve_lexical", "fn:os_err", "fn:read_bytes", "fn:decode_lossy", "fn:key", "static:NID_REGISTRY", "static:NID_CACHE", "fn:nid", "fn:is_local_symbol", "fn:target_root", "fn:symbol_node_id", "enum:Raw", "fn:type_name", "fn:from_toml", "fn:from_json", "fn:get", "fn:as_table", "fn:truthy", "struct:Config", "fn:defaults", "fn:to_value", "const:CONFIG_KEYS", "fn:config_type_ok", "fn:load_config", "fn:read_text", "fn:excluded", "fn:glob_files_checked", "fn:parse_toml_raw", "fn:manifest_package", "fn:manifest_index", "fn:crate_for_rel", "struct:CargoDep", "fn:record_deps", "fn:parse_cargo_dependencies_detailed", "fn:workspace_dependency_map", "fn:raw_str", "fn:module_parts", "fn:expand_use_tree", "fn:resolve_item_path", "fn:chars_of", "fn:word_at", "fn:skip_py_ws", "fn:lean_gap_search", "fn:rust_unsafe_search", "fn:lean_axiom_search", "fn:use_line_match", "fn:module_decl_match", "fn:use_statements", "fn:ident_at", "fn:path_at", "fn:qualified_paths", "fn:call_paths", "fn:alias_occurrences", "fn:token_findall", "fn:lean_imports", "fn:proof_negation_search", "fn:proof_label_match", "fn:exact_name_mentions", "fn:markdown_lean_links", "fn:backtick_lean_item", "fn:parse_proof_links", "fn:recorded_hashes", "fn:path_candidates", "struct:LineEntry", "fn:to_value", "fn:clone_candidates", "const:ROLE_DEFINITION", "const:ROLE_IMPORT", "fn:varint", "enum:FieldValue", "fn:fields", "fn:packed_ints", "fn:decode_strict_utf8", "struct:ScipOccurrence", "struct:ScipRelationship", "struct:ScipSymbolInfo", "struct:ScipDocument", "fn:parse_scip", "fn:parse_scip_metadata", "fn:gap_signals", "fn:sccs", "fn:vstr", "fn:vint", "fn:obj_set", "fn:str_list", "fn:sorted_counter_value", "const:EXTRACTION_TOOLS", "const:GENERIC_ITEM_NAMES", "fn:norm_item_name", "fn:declared_item_names", "fn:extraction_fingerprints", "fn:resolve_unique_path", "fn:toml_strings", "struct:ExtractionResult", "fn:infer_extraction_links", "fn:unique_best", "fn:load_audit_baseline", "fn:audit_baseline_document", "fn:linked_rust_lean_pairs", "fn:build_security_audit", "const:SUGGESTION_GATES", "fn:build_suggestions", "const:FUZZ_HARNESS_TOKENS", "const:FUZZ_EXCLUDED_TOKENS", "const:FUZZ_GATES", "fn:fuzz_harnesses", "fn:stem_tokens", "fn:harness_overlap", "fn:harness_for", "fn:build_fuzz_plan", "fn:relative_score", "fn:deviation_report", "fn:validate_graph", "fn:premise_stats", "struct:NodeStore", "fn:new", "fn:set", "fn:setdefault", "fn:contains", "fn:get", "fn:add_edge", "fn:build", "fn:bump_ref", "fn:bump_seen"]
  fnCount := 115
  itemCount := 138
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Atlas graph builder, impact and modes converted to Rust (next31); differential vs Python 68/68 + 1047/1047"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 4, std::process/process:: = 0, std::env/env:: = 2, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 20, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "5202fbde6468b708f4a53126155dc1256695695a0fd7dd315845ce3999a5628e"
  obligationCount := 12

theorem atlas_selfbind_src_atlas_graph_valid :
    Valid binding_src_atlas_graph "df3b6360b27871045902b8f9baa8a7d4161c70e2b908ea5c6a20cae53edbd6f7" "atlas_selfbind_src_atlas_graph_valid" 115 138 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_atlas_impact : Binding where
  segment := "src_atlas_impact"
  source := "crates/mizan-atlas-tools/src/atlas_impact.rs"
  sha256 := "dcec4300e1901f3e945d1119747493fe050330d68822e323288a5c8d7bb11b22"
  cardSha256 := "5c05d33877ba1bbc715aa41dd96fd6e27a30ed0e5198f9f1a3fbeebcb436e865"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_atlas_impact_valid"
  items := ["const:DIMENSIONS", "fn:get_str", "fn:check_dimensions", "fn:check_query_depth", "struct:ImpactIndex", "fn:impact_index", "fn:exact_match_index", "fn:impact_with_index", "fn:expand", "fn:impact"]
  explanationItems := ["const:DIMENSIONS", "fn:get_str", "fn:check_dimensions", "fn:check_query_depth", "struct:ImpactIndex", "fn:impact_index", "fn:exact_match_index", "fn:impact_with_index", "fn:expand", "fn:impact"]
  fnCount := 8
  itemCount := 10
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Atlas graph builder, impact and modes converted to Rust (next31); differential vs Python 68/68 + 1047/1047"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 0, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 0, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "37e34ce922175e725912a895b03b2df1c5251409ebde42e589351cb2e7fc597b"
  obligationCount := 6

theorem atlas_selfbind_src_atlas_impact_valid :
    Valid binding_src_atlas_impact "dcec4300e1901f3e945d1119747493fe050330d68822e323288a5c8d7bb11b22" "atlas_selfbind_src_atlas_impact_valid" 8 10 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_atlas_items : Binding where
  segment := "src_atlas_items"
  source := "crates/mizan-atlas-tools/src/atlas_items.rs"
  sha256 := "1bab5a402b63e7449311f58a62d769daffbae8aa0683cd74cdf4a76a88fd7379"
  cardSha256 := "a6a1ac84630cc99b83d715d2d1a2c89a3dbdece72f20e0c708fe19bb9cb56648"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_atlas_items_valid"
  items := ["fn:strip_rust", "fn:strip_lean", "fn:is_word", "fn:is_name_start", "fn:is_space", "const:RUST_KEYWORDS", "const:LEAN_KEYWORDS", "fn:valid_item", "fn:skip_ws", "fn:eat_word", "fn:eat_ws1", "fn:rust_qualifier_ends", "fn:rust_item_at", "fn:attr_end", "const:RUST_KINDS", "const:RUST_KINDS_INLINE", "const:LEAN_KINDS", "const:LEAN_MODIFIERS", "fn:rust_anchored", "fn:rust_macro_anchored", "fn:lean_item_at", "fn:lean_anchored", "fn:decl_keyword_search", "fn:inline_items", "fn:item_match", "fn:items_match", "fn:anchored_raw", "fn:decl_like"]
  explanationItems := ["fn:strip_rust", "fn:strip_lean", "fn:is_word", "fn:is_name_start", "fn:is_space", "const:RUST_KEYWORDS", "const:LEAN_KEYWORDS", "fn:valid_item", "fn:skip_ws", "fn:eat_word", "fn:eat_ws1", "fn:rust_qualifier_ends", "fn:rust_item_at", "fn:attr_end", "const:RUST_KINDS", "const:RUST_KINDS_INLINE", "const:LEAN_KINDS", "const:LEAN_MODIFIERS", "fn:rust_anchored", "fn:rust_macro_anchored", "fn:lean_item_at", "fn:lean_anchored", "fn:decl_keyword_search", "fn:inline_items", "fn:item_match", "fn:items_match", "fn:anchored_raw", "fn:decl_like"]
  fnCount := 22
  itemCount := 28
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Atlas graph builder, impact and modes converted to Rust (next31); differential vs Python 68/68 + 1047/1047"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 0, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 0, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "37e34ce922175e725912a895b03b2df1c5251409ebde42e589351cb2e7fc597b"
  obligationCount := 7

theorem atlas_selfbind_src_atlas_items_valid :
    Valid binding_src_atlas_items "1bab5a402b63e7449311f58a62d769daffbae8aa0683cd74cdf4a76a88fd7379" "atlas_selfbind_src_atlas_items_valid" 22 28 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_atlas_modes : Binding where
  segment := "src_atlas_modes"
  source := "crates/mizan-atlas-tools/src/atlas_modes.rs"
  sha256 := "ade066c179b7d2fc02e9db5fd03011fc31ba33acd8a3fe486cf7b68d013317d8"
  cardSha256 := "1302297304c4e684e5760972df7f728cf9fddd25d8b7876ef6c971ff39369e47"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_atlas_modes_valid"
  items := ["type:ModeResult", "const:DIMENSION_KEYS", "fn:err_value", "fn:err_key", "fn:err_type", "fn:req", "fn:get_or", "fn:as_list", "fn:iter_values", "fn:as_str", "fn:num_f64", "fn:is_int_not_bool", "fn:py_round", "fn:py_round_int", "fn:log1p_checked", "fn:slice_cap_len", "fn:slice_cap", "fn:py_cmp", "fn:sort_fallible", "fn:py_repr", "fn:node_list", "fn:degree_map", "fn:vector_from_map", "fn:pattern_vector", "fn:directed_pattern_vector", "fn:bray_curtis_similarity", "fn:bray_curtis_f64", "fn:similar", "fn:systematic_patterns", "fn:relative_score", "fn:py_is_space", "fn:py_is_word", "fn:py_strip", "fn:starts_with_at", "fn:ends_with_before", "fn:strip_rust_comments_and_strings", "fn:strip_lean_comments_and_strings", "fn:word_boundary_before", "fn:word_boundary_after", "fn:admit_end_ok", "fn:find_lean_gap", "fn:find_lean_axiom", "fn:find_rust_unsafe", "fn:gap_signals", "fn:sccs", "fn:deviation_report", "fn:load_audit_baseline", "fn:audit_baseline_document", "fn:baseline_write_payload", "fn:linked_rust_lean_pairs", "fn:cmp_opt_str", "fn:sort_pairs", "enum:Num", "fn:add", "fn:to_value", "fn:truthy", "fn:as_f64", "fn:build_security_audit", "const:SUGGESTION_GATES", "fn:build_suggestions", "struct:ImpactIndex", "fn:impact_index", "fn:impact_with_index", "fn:expand", "fn:impact_subset", "const:FUZZ_HARNESS_TOKENS", "const:FUZZ_EXCLUDED_TOKENS", "const:FUZZ_GATES", "fn:path_parts", "fn:path_stem", "fn:fuzz_harnesses", "fn:stem_tokens", "fn:harness_overlap", "fn:harness_for", "fn:build_fuzz_plan", "fn:validate_fuzz_command", "fn:patterns_mode", "fn:audit_mode", "fn:audit_baseline_mode", "fn:suggestions_mode", "fn:fuzz_plan_mode", "fn:fuzz_run_mode", "fn:write_mode"]
  explanationItems := ["type:ModeResult", "const:DIMENSION_KEYS", "fn:err_value", "fn:err_key", "fn:err_type", "fn:req", "fn:get_or", "fn:as_list", "fn:iter_values", "fn:as_str", "fn:num_f64", "fn:is_int_not_bool", "fn:py_round", "fn:py_round_int", "fn:log1p_checked", "fn:slice_cap_len", "fn:slice_cap", "fn:py_cmp", "fn:sort_fallible", "fn:py_repr", "fn:node_list", "fn:degree_map", "fn:vector_from_map", "fn:pattern_vector", "fn:directed_pattern_vector", "fn:bray_curtis_similarity", "fn:bray_curtis_f64", "fn:similar", "fn:systematic_patterns", "fn:relative_score", "fn:py_is_space", "fn:py_is_word", "fn:py_strip", "fn:starts_with_at", "fn:ends_with_before", "fn:strip_rust_comments_and_strings", "fn:strip_lean_comments_and_strings", "fn:word_boundary_before", "fn:word_boundary_after", "fn:admit_end_ok", "fn:find_lean_gap", "fn:find_lean_axiom", "fn:find_rust_unsafe", "fn:gap_signals", "fn:sccs", "fn:deviation_report", "fn:load_audit_baseline", "fn:audit_baseline_document", "fn:baseline_write_payload", "fn:linked_rust_lean_pairs", "fn:cmp_opt_str", "fn:sort_pairs", "enum:Num", "fn:add", "fn:to_value", "fn:truthy", "fn:as_f64", "fn:build_security_audit", "const:SUGGESTION_GATES", "fn:build_suggestions", "struct:ImpactIndex", "fn:impact_index", "fn:impact_with_index", "fn:expand", "fn:impact_subset", "const:FUZZ_HARNESS_TOKENS", "const:FUZZ_EXCLUDED_TOKENS", "const:FUZZ_GATES", "fn:path_parts", "fn:path_stem", "fn:fuzz_harnesses", "fn:stem_tokens", "fn:harness_overlap", "fn:harness_for", "fn:build_fuzz_plan", "fn:validate_fuzz_command", "fn:patterns_mode", "fn:audit_mode", "fn:audit_baseline_mode", "fn:suggestions_mode", "fn:fuzz_plan_mode", "fn:fuzz_run_mode", "fn:write_mode"]
  fnCount := 75
  itemCount := 83
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Atlas graph builder, impact and modes converted to Rust (next31); differential vs Python 68/68 + 1047/1047"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 2, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 22, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "ad6f684d398bfd7ae0e549573d069bad73f67e7a3878ba013296b608a2721f13"
  obligationCount := 21

theorem atlas_selfbind_src_atlas_modes_valid :
    Valid binding_src_atlas_modes "ade066c179b7d2fc02e9db5fd03011fc31ba33acd8a3fe486cf7b68d013317d8" "atlas_selfbind_src_atlas_modes_valid" 75 83 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_atlas_premise : Binding where
  segment := "src_atlas_premise"
  source := "crates/mizan-atlas-tools/src/atlas_premise.rs"
  sha256 := "548f3224fb8a69a1c5a81cf763e8a6d16713b1bbd8055b5498df0058d97b93a4"
  cardSha256 := "c0aac920650a66a9ad0fd654215f9cd7ba75c396d75883048d3e5ddff061084b"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_atlas_premise_valid"
  items := ["const:SCHEMA_VERSION", "const:STATUSES", "const:DISCHARGED", "const:LINK_KINDS", "const:FORBIDDEN_CLAIMS", "fn:is_hex64", "fn:blank", "fn:strip_rust_checker", "fn:strip_lean_checker", "fn:span_hash", "fn:py_strip_end", "fn:attr_start", "type:Decl", "fn:word_at", "fn:skip_ws", "fn:rust_decls", "fn:test_attr_search", "fn:lean_decls", "fn:lean_top_match", "fn:python_decls", "fn:declarations", "fn:name_matches", "struct:Checker", "fn:resolve_link", "fn:status_rules", "struct:LeafResult", "fn:premise_summary", "fn:check_registry_summary"]
  explanationItems := ["const:SCHEMA_VERSION", "const:STATUSES", "const:DISCHARGED", "const:LINK_KINDS", "const:FORBIDDEN_CLAIMS", "fn:is_hex64", "fn:blank", "fn:strip_rust_checker", "fn:strip_lean_checker", "fn:span_hash", "fn:py_strip_end", "fn:attr_start", "type:Decl", "fn:word_at", "fn:skip_ws", "fn:rust_decls", "fn:test_attr_search", "fn:lean_decls", "fn:lean_top_match", "fn:python_decls", "fn:declarations", "fn:name_matches", "struct:Checker", "fn:resolve_link", "fn:status_rules", "struct:LeafResult", "fn:premise_summary", "fn:check_registry_summary"]
  fnCount := 20
  itemCount := 28
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Atlas graph builder, impact and modes converted to Rust (next31); differential vs Python 68/68 + 1047/1047"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 4, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 4, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "4a4f32808a65092923720d873f1c1b0466e15140687248c73dbcd9c8c8cf7db9"
  obligationCount := 6

theorem atlas_selfbind_src_atlas_premise_valid :
    Valid binding_src_atlas_premise "548f3224fb8a69a1c5a81cf763e8a6d16713b1bbd8055b5498df0058d97b93a4" "atlas_selfbind_src_atlas_premise_valid" 20 28 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_atlas_repair : Binding where
  segment := "src_atlas_repair"
  source := "crates/mizan-atlas-tools/src/atlas_repair.rs"
  sha256 := "a9ff942d545b0e57882dadbe6c5c6fb6fe86d10ad45fd081dd04ffe4f716be66"
  cardSha256 := "944b677766f61424e03b575e3a43440906d3b61594ec4a2e12de2247c7a837d7"
  level := "empirical-only"
  theoremName := "atlas_selfbind_src_atlas_repair_valid"
  items := ["const:MAX_LABELS", "const:MAX_POINTS", "const:MAX_TEXT", "const:FRESHNESS_CAP", "const:RESERVED_IDS", "const:ALLOWED_LABELS", "const:BANNED_LABELS", "struct:Evidence", "struct:Calibration", "fn:valid_segment_id", "fn:valid_label", "fn:duplicate_json_key", "fn:valid_theorem_binding", "fn:decisive_bound", "fn:proof_score", "fn:derive", "fn:semantic_id", "enum:GateOutcome", "fn:intersect", "fn:get_str", "fn:get_u64", "fn:parse_evidence", "fn:verify_segment", "fn:verify_registry", "struct:FreshnessLedger", "fn:new", "fn:verify_and_record", "fn:is_fresh", "fn:len", "fn:is_empty", "fn:render"]
  explanationItems := ["const:MAX_LABELS", "const:MAX_POINTS", "const:MAX_TEXT", "const:FRESHNESS_CAP", "const:RESERVED_IDS", "const:ALLOWED_LABELS", "const:BANNED_LABELS", "struct:Evidence", "struct:Calibration", "fn:valid_segment_id", "fn:valid_label", "fn:duplicate_json_key", "fn:valid_theorem_binding", "fn:decisive_bound", "fn:proof_score", "fn:derive", "fn:semantic_id", "enum:GateOutcome", "fn:intersect", "fn:get_str", "fn:get_u64", "fn:parse_evidence", "fn:verify_segment", "fn:verify_registry", "struct:FreshnessLedger", "fn:new", "fn:verify_and_record", "fn:is_fresh", "fn:len", "fn:is_empty", "fn:render"]
  fnCount := 20
  itemCount := 31
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Atlas repair closures library: gate intersection, trust/tier re-derivation, calibrated trust display, strict schema, semantic identity, freshness ledger"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 0, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 2, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "Library not yet wired into code_atlas segment verification; signed intent/anchor/governance not integrated; trust constants unmeasured on real segments; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "006c4fdfa66ae5b821c3f2b7cdad37d8eb13a115d64d5d1dac2dc024aba239c2"
  obligationCount := 10

theorem atlas_selfbind_src_atlas_repair_valid :
    Valid binding_src_atlas_repair "a9ff942d545b0e57882dadbe6c5c6fb6fe86d10ad45fd081dd04ffe4f716be66" "atlas_selfbind_src_atlas_repair_valid" 20 31 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_atlas_toml : Binding where
  segment := "src_atlas_toml"
  source := "crates/mizan-atlas-tools/src/atlas_toml.rs"
  sha256 := "712097db3518324ce5f37ffa2502ba9e26fad69664c736d898c3742be60e78e8"
  cardSha256 := "6aff3392f12853dbf41045436198323345e2ee8ec336732d9a42476400729ae8"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_atlas_toml_valid"
  items := ["fn:parse", "struct:Parser", "type:Table", "fn:table_get_mut", "fn:navigate", "fn:insert_path", "fn:peek", "fn:err", "fn:starts", "fn:skip_ws_comments_newlines", "fn:skip_inline_ws", "fn:document", "fn:key_path", "fn:value", "fn:bare_value", "fn:array", "fn:inline_table", "fn:basic_string", "fn:escape", "fn:multiline_basic_string", "fn:skip_ws_comments_newlines_no_comment", "fn:literal_string", "fn:multiline_literal_string"]
  explanationItems := ["fn:parse", "struct:Parser", "type:Table", "fn:table_get_mut", "fn:navigate", "fn:insert_path", "fn:peek", "fn:err", "fn:starts", "fn:skip_ws_comments_newlines", "fn:skip_inline_ws", "fn:document", "fn:key_path", "fn:value", "fn:bare_value", "fn:array", "fn:inline_table", "fn:basic_string", "fn:escape", "fn:multiline_basic_string", "fn:skip_ws_comments_newlines_no_comment", "fn:literal_string", "fn:multiline_literal_string"]
  fnCount := 21
  itemCount := 23
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Atlas graph builder, impact and modes converted to Rust (next31); differential vs Python 68/68 + 1047/1047"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 0, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 3, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "0d3635972a877a3fa3205a798f41318465599d242378d00cc93201fabcc2af0a"
  obligationCount := 6

theorem atlas_selfbind_src_atlas_toml_valid :
    Valid binding_src_atlas_toml "712097db3518324ce5f37ffa2502ba9e26fad69664c736d898c3742be60e78e8" "atlas_selfbind_src_atlas_toml_valid" 21 23 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_atlas_write : Binding where
  segment := "src_atlas_write"
  source := "crates/mizan-atlas-tools/src/atlas_write.rs"
  sha256 := "4ebf154d65d17bdf49f445f0ed6a2de7c11d630295b682583329d1bb9d16f245"
  cardSha256 := "9ec2474557d220b9da58ce984b8a62052ff9b68f6c244adb1464b4e16759f6f2"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_atlas_write_valid"
  items := ["type:WriteResult", "fn:err_value", "fn:err_key", "fn:err_type", "fn:os_err", "fn:req", "fn:get_or", "fn:iter_values", "fn:dedup_obj", "fn:obj_set", "fn:num_f64", "fn:num_req", "fn:py_repr", "fn:py_str", "fn:html_escape", "fn:fmt1", "fn:index_int", "fn:svg", "fn:py_len", "fn:slice20", "fn:path_name", "fn:summary", "fn:dumps_compact", "fn:escape_compact", "fn:write_compact", "fn:dumps_indent", "fn:write_text", "fn:write_outputs", "fn:bare_report", "fn:py_path_str", "fn:py_join_str", "fn:resolve_lexical", "fn:excluded", "fn:glob_files_checked", "fn:config_value", "fn:tool_source_bytes", "fn:premise_checker_bytes", "fn:fingerprint", "fn:collect", "fn:read_registry", "fn:load_cache", "fn:build_cached", "fn:store_cache", "fn:run_scip", "fn:exit_code", "fn:cargo_binary", "fn:is_executable", "struct:FuzzOutcome", "type:FuzzRunner", "fn:tail_chars", "fn:run_cargo", "fn:run_fuzz_plan_with_runner", "fn:run_fuzz_plan", "mod:tests", "fn:data", "fn:svg_escapes_and_rejects_unknown_mode", "fn:summary_strips_config_path_to_name", "fn:compact_dumps_has_no_spaces", "fn:fuzz_validation_rejects_bool_limit_and_tampered_command"]
  explanationItems := ["type:WriteResult", "fn:err_value", "fn:err_key", "fn:err_type", "fn:os_err", "fn:req", "fn:get_or", "fn:iter_values", "fn:dedup_obj", "fn:obj_set", "fn:num_f64", "fn:num_req", "fn:py_repr", "fn:py_str", "fn:html_escape", "fn:fmt1", "fn:index_int", "fn:svg", "fn:py_len", "fn:slice20", "fn:path_name", "fn:summary", "fn:dumps_compact", "fn:escape_compact", "fn:write_compact", "fn:dumps_indent", "fn:write_text", "fn:write_outputs", "fn:bare_report", "fn:py_path_str", "fn:py_join_str", "fn:resolve_lexical", "fn:excluded", "fn:glob_files_checked", "fn:config_value", "fn:tool_source_bytes", "fn:premise_checker_bytes", "fn:fingerprint", "fn:collect", "fn:read_registry", "fn:load_cache", "fn:build_cached", "fn:store_cache", "fn:run_scip", "fn:exit_code", "fn:cargo_binary", "fn:is_executable", "struct:FuzzOutcome", "type:FuzzRunner", "fn:tail_chars", "fn:run_cargo", "fn:run_fuzz_plan_with_runner", "fn:run_fuzz_plan", "mod:tests", "fn:data", "fn:svg_escapes_and_rejects_unknown_mode", "fn:summary_strips_config_path_to_name", "fn:compact_dumps_has_no_spaces", "fn:fuzz_validation_rejects_bool_limit_and_tampered_command"]
  fnCount := 55
  itemCount := 59
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Atlas write/cache/fuzz-execution/SCIP modes converted from Python, differential 283/283 exact (next32)"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 29, std::process/process:: = 5, std::env/env:: = 8, Command:: = 2. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 2, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "Interface-only: no Lean model; bin wiring integrated next32; foreign-root fingerprint frame not Python-interchangeable; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "4a38a5bf0e3bd29620d0f6c4d4ea3676b1680a3ead2b41dcaea0a4bad2f49852"
  obligationCount := 17

theorem atlas_selfbind_src_atlas_write_valid :
    Valid binding_src_atlas_write "4ebf154d65d17bdf49f445f0ed6a2de7c11d630295b682583329d1bb9d16f245" "atlas_selfbind_src_atlas_write_valid" 55 59 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_bin_atlas_remote_diff : Binding where
  segment := "src_bin_atlas_remote_diff"
  source := "crates/mizan-atlas-tools/src/bin/atlas_remote_diff.rs"
  sha256 := "ded9aa287af3ba4ebceaf9fa70f8d8c4fa231749d663781b4a6183bb85622e87"
  cardSha256 := "00455ef3eda16b00cd99e10a44ab07d69bb94f8c3de1121b54da1ee70d98f525"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_bin_atlas_remote_diff_valid"
  items := ["const:SCHEMA", "const:REMOTE_SCHEMA", "const:USAGE", "const:HELP", "const:SPEC", "struct:DiffError", "fn:de", "fn:exclusion_reason", "const:EXCLUDED_DIRS", "struct:LocalManifest", "fn:local_manifest", "fn:walk", "fn:rel_posix", "fn:is_hex", "fn:check_rel_path", "struct:Remote", "fn:validate_remote_manifest", "fn:py_str", "fn:py_repr", "struct:Diff", "fn:compare_manifests", "fn:impact_for_paths", "fn:expand", "fn:build_report", "enum:FetchError", "fn:connector_read", "fn:fetch_remote_manifest", "fn:load_atlas_for_impact", "fn:read_text", "fn:run", "fn:main"]
  explanationItems := ["const:SCHEMA", "const:REMOTE_SCHEMA", "const:USAGE", "const:HELP", "const:SPEC", "struct:DiffError", "fn:de", "fn:exclusion_reason", "const:EXCLUDED_DIRS", "struct:LocalManifest", "fn:local_manifest", "fn:walk", "fn:rel_posix", "fn:is_hex", "fn:check_rel_path", "struct:Remote", "fn:validate_remote_manifest", "fn:py_str", "fn:py_repr", "struct:Diff", "fn:compare_manifests", "fn:impact_for_paths", "fn:expand", "fn:build_report", "enum:FetchError", "fn:connector_read", "fn:fetch_remote_manifest", "fn:load_atlas_for_impact", "fn:read_text", "fn:run", "fn:main"]
  fnCount := 20
  itemCount := 31
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Rust conversion of atlas_remote_diff, gen_code_map, code_atlas core subset; differential-tested vs Python original"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 8, std::process/process:: = 6, std::env/env:: = 4, Command:: = 1. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 8, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only, shared Python-semantics helpers duplicated across tool crates pending dedup; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "55365b068536f9ce7c7f5ec90e2227a6fd5ae92af40b26ec497e0e975ca0bd74"
  obligationCount := 6

theorem atlas_selfbind_src_bin_atlas_remote_diff_valid :
    Valid binding_src_bin_atlas_remote_diff "ded9aa287af3ba4ebceaf9fa70f8d8c4fa231749d663781b4a6183bb85622e87" "atlas_selfbind_src_bin_atlas_remote_diff_valid" 20 31 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_bin_code_atlas : Binding where
  segment := "src_bin_code_atlas"
  source := "crates/mizan-atlas-tools/src/bin/code_atlas.rs"
  sha256 := "b47ea7f27027e6f865b16460bbac9aad0e8bef5ce83b5e49af3c7444687c66ab"
  cardSha256 := "7312e6f296689094804d2eeb47e39eb5e9dab8e303abb2d33cd98ac2a2857ab8"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_bin_code_atlas_valid"
  items := ["const:USAGE", "const:HELP", "const:SPEC", "struct:Config", "fn:default_config", "const:CONFIG_KEYS", "fn:config_type_ok", "fn:load_config", "fn:excluded", "fn:glob_files_checked", "fn:decode_lossy", "fn:key", "fn:nid", "fn:line_id", "fn:strip_rust", "fn:strip_lean", "fn:is_word", "fn:is_name_start", "fn:is_space", "const:RUST_KEYWORDS", "const:LEAN_KEYWORDS", "fn:valid_item", "fn:skip_ws", "fn:eat_word", "fn:eat_ws1", "fn:rust_qualifier_ends", "fn:rust_item_at", "fn:attr_end", "const:RUST_KINDS", "const:RUST_KINDS_INLINE", "const:LEAN_KINDS", "const:LEAN_MODIFIERS", "fn:rust_anchored", "fn:rust_macro_anchored", "fn:lean_item_at", "fn:lean_anchored", "fn:decl_keyword_search", "fn:inline_items", "fn:item_match", "fn:fast_search", "fn:definition_search", "fn:default_root", "fn:print_json", "fn:fail", "fn:main"]
  explanationItems := ["const:USAGE", "const:HELP", "const:SPEC", "struct:Config", "fn:default_config", "const:CONFIG_KEYS", "fn:config_type_ok", "fn:load_config", "fn:excluded", "fn:glob_files_checked", "fn:decode_lossy", "fn:key", "fn:nid", "fn:line_id", "fn:strip_rust", "fn:strip_lean", "fn:is_word", "fn:is_name_start", "fn:is_space", "const:RUST_KEYWORDS", "const:LEAN_KEYWORDS", "fn:valid_item", "fn:skip_ws", "fn:eat_word", "fn:eat_ws1", "fn:rust_qualifier_ends", "fn:rust_item_at", "fn:attr_end", "const:RUST_KINDS", "const:RUST_KINDS_INLINE", "const:LEAN_KINDS", "const:LEAN_MODIFIERS", "fn:rust_anchored", "fn:rust_macro_anchored", "fn:lean_item_at", "fn:lean_anchored", "fn:decl_keyword_search", "fn:inline_items", "fn:item_match", "fn:fast_search", "fn:definition_search", "fn:default_root", "fn:print_json", "fn:fail", "fn:main"]
  fnCount := 34
  itemCount := 45
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Rust conversion of atlas_remote_diff, gen_code_map, code_atlas core subset; differential-tested vs Python original"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 16, std::process/process:: = 2, std::env/env:: = 6, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 1, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only, shared Python-semantics helpers duplicated across tool crates pending dedup; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "99f06bccaf60b989caa6cd511494d4c7e64f89b6012ebdd9d3d9d87168949211"
  obligationCount := 6

theorem atlas_selfbind_src_bin_code_atlas_valid :
    Valid binding_src_bin_code_atlas "b47ea7f27027e6f865b16460bbac9aad0e8bef5ce83b5e49af3c7444687c66ab" "atlas_selfbind_src_bin_code_atlas_valid" 34 45 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_bin_gen_code_map : Binding where
  segment := "src_bin_gen_code_map"
  source := "crates/mizan-atlas-tools/src/bin/gen_code_map.rs"
  sha256 := "bd7f66aceac317c9a93d9db43d9bc01842bf0d116fa55ef961d6ad59dacdc5c5"
  cardSha256 := "dae0639c01327a2a81bc75af3e53906829f7274bf69c72880adc7c6dec8796b3"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_bin_gen_code_map_valid"
  items := ["const:HTML_TEMPLATE", "fn:root_dir", "fn:cargo_bin_dir", "fn:run", "fn:stdout", "fn:stderr", "fn:which", "fn:is_executable", "fn:tool_version", "fn:count_lines", "fn:read_text", "struct:Module", "struct:Crate", "fn:strip_ansi", "fn:find_engine_refs", "fn:word_char", "fn:match_engine_at", "fn:find_prefix_refs", "fn:main", "fn:write_file"]
  explanationItems := ["const:HTML_TEMPLATE", "fn:root_dir", "fn:cargo_bin_dir", "fn:run", "fn:stdout", "fn:stderr", "fn:which", "fn:is_executable", "fn:tool_version", "fn:count_lines", "fn:read_text", "struct:Module", "struct:Crate", "fn:strip_ansi", "fn:find_engine_refs", "fn:word_char", "fn:match_engine_at", "fn:find_prefix_refs", "fn:main", "fn:write_file"]
  fnCount := 17
  itemCount := 20
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Rust conversion of atlas_remote_diff, gen_code_map, code_atlas core subset; differential-tested vs Python original"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 13, std::process/process:: = 20, std::env/env:: = 16, Command:: = 1. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 0, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only, shared Python-semantics helpers duplicated across tool crates pending dedup; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "d4b4a8ec21a863c8e51561222bd346ddda27e762d9632deb0b197044253fbc5f"
  obligationCount := 7

theorem atlas_selfbind_src_bin_gen_code_map_valid :
    Valid binding_src_bin_gen_code_map "bd7f66aceac317c9a93d9db43d9bc01842bf0d116fa55ef961d6ad59dacdc5c5" "atlas_selfbind_src_bin_gen_code_map_valid" 17 20 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_globmatch : Binding where
  segment := "src_globmatch"
  source := "crates/mizan-atlas-tools/src/globmatch.rs"
  sha256 := "2f3e99c2dddb73bbed4049b879267280c1f7de0d6bb0c906ecc955b20833d292"
  cardSha256 := "3ee3eac8a217f722f5cba77be8978a6ca3b05a2248cf7780fe95e574fd6009b0"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_globmatch_valid"
  items := ["fn:fnmatch", "fn:fnmatch_inner", "fn:has_magic", "fn:glob_files", "fn:list_dir", "fn:walk_pattern"]
  explanationItems := ["fn:fnmatch", "fn:fnmatch_inner", "fn:has_magic", "fn:glob_files", "fn:list_dir", "fn:walk_pattern"]
  fnCount := 6
  itemCount := 6
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Rust conversion of atlas_remote_diff, gen_code_map, code_atlas core subset; differential-tested vs Python original"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 2, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 0, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only, shared Python-semantics helpers duplicated across tool crates pending dedup; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "178dc05602915a9a1299c66114911a239d38ae6d9385a18ecedfe66a9958ad33"
  obligationCount := 6

theorem atlas_selfbind_src_globmatch_valid :
    Valid binding_src_globmatch "2f3e99c2dddb73bbed4049b879267280c1f7de0d6bb0c906ecc955b20833d292" "atlas_selfbind_src_globmatch_valid" 6 6 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_hash : Binding where
  segment := "src_hash"
  source := "crates/mizan-atlas-tools/src/hash.rs"
  sha256 := "d28017036434ae009a7d975b2e0b4994843ed115564fbeac0d563117aca4c38c"
  cardSha256 := "0d6cb18fe1c05475a67cfb49838cda0d4a485ce0d7dd5f84f011112a8ebe36b1"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_hash_valid"
  items := ["fn:hex", "fn:sha1_hex", "const:K256", "fn:sha256_hex", "fn:git_blob_sha"]
  explanationItems := ["fn:hex", "fn:sha1_hex", "const:K256", "fn:sha256_hex", "fn:git_blob_sha"]
  fnCount := 4
  itemCount := 5
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Rust conversion of atlas_remote_diff, gen_code_map, code_atlas core subset; differential-tested vs Python original"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 0, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 0, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only, shared Python-semantics helpers duplicated across tool crates pending dedup; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "213039713e468011239c1e5c63e96a18bb11a448c66fba16569af922ba2d7a2e"
  obligationCount := 4

theorem atlas_selfbind_src_hash_valid :
    Valid binding_src_hash "d28017036434ae009a7d975b2e0b4994843ed115564fbeac0d563117aca4c38c" "atlas_selfbind_src_hash_valid" 4 5 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_json : Binding where
  segment := "src_json"
  source := "crates/mizan-atlas-tools/src/json.rs"
  sha256 := "46679ce71fcd323d4fb1dd41c7144e3e9d5fc19514619f995f5c250599e03e2a"
  cardSha256 := "4242835080cad871b2ce67812818d123b1f2e738098872e05dfae3e13a50e02e"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_json_valid"
  items := ["enum:Value", "fn:get", "fn:as_str", "fn:as_list", "fn:as_obj", "fn:truthy", "fn:type_name", "fn:obj", "fn:s", "struct:ParseError", "const:MAX_DEPTH", "struct:Parser", "fn:err", "fn:peek", "fn:ws", "fn:value", "fn:lit", "fn:number", "fn:string", "fn:hex4", "fn:array", "fn:object", "fn:parse", "fn:escape_str", "fn:py_float", "fn:py_float_repr", "struct:DumpsOpts", "fn:dumps", "fn:write_value", "fn:cmp_str", "mod:tests", "fn:deep_nesting_is_typed_error_not_abort"]
  explanationItems := ["enum:Value", "fn:get", "fn:as_str", "fn:as_list", "fn:as_obj", "fn:truthy", "fn:type_name", "fn:obj", "fn:s", "struct:ParseError", "const:MAX_DEPTH", "struct:Parser", "fn:err", "fn:peek", "fn:ws", "fn:value", "fn:lit", "fn:number", "fn:string", "fn:hex4", "fn:array", "fn:object", "fn:parse", "fn:escape_str", "fn:py_float", "fn:py_float_repr", "struct:DumpsOpts", "fn:dumps", "fn:write_value", "fn:cmp_str", "mod:tests", "fn:deep_nesting_is_typed_error_not_abort"]
  fnCount := 26
  itemCount := 32
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Python-semantics JSON for atlas_remote_diff, gen_code_map, code_atlas: order-preserving Value with int/float distinction, parser with Python json error strings for common defects, duplicate keys replace at first insertion position, dumps with indent/sort_keys/ensure_ascii and Python float rendering (py_float specials Infinity/NaN for JSON, py_float_repr inf/nan for repr/str contexts), nesting capped at MAX_DEPTH 128 as typed error; differential-tested vs Python original"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 0, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 0, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only. Declared scoped-out limits in source (LOCK4 D'): integer-syntax outside i64 refused with a typed error (never degraded to float, saturated, or wrapped), nesting depth over 128 refused typed, unpaired surrogate escapes substitute U+FFFD; values built programmatically deeper than the cap are the builder's responsibility (dumps/drop recursion residual, unreachable from parsed input); declared partial wiring: repr/str-context callers outside json.rs still call py_float and render specials as Infinity/NaN until a future lock migrates them. Shared Python-semantics helpers duplicated across tool crates pending dedup. Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "16a26c8573382b339429e0504c418df241f3de72f7bf1548794ac939ea8fc6dd"
  obligationCount := 10

theorem atlas_selfbind_src_json_valid :
    Valid binding_src_json "46679ce71fcd323d4fb1dd41c7144e3e9d5fc19514619f995f5c250599e03e2a" "atlas_selfbind_src_json_valid" 26 32 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_lib : Binding where
  segment := "src_lib"
  source := "crates/mizan-atlas-tools/src/lib.rs"
  sha256 := "4532dc4f8f96a8f56b03f022cfb2707df42cbe9ff111ba4f0c10a13a44c6bfa8"
  cardSha256 := "de8d955a1cf8b1577128029367f12a2684a6fd66bca2a96cde0387c2a88721e1"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_lib_valid"
  items := ["mod:argparse", "mod:atlas_contract", "mod:atlas_fragment12", "mod:atlas_gate", "mod:atlas_general_gate", "mod:atlas_graph", "mod:atlas_impact", "mod:atlas_items", "mod:atlas_modes", "mod:atlas_premise", "mod:atlas_repair", "mod:atlas_toml", "mod:atlas_write", "mod:globmatch", "mod:hash", "mod:json", "mod:py", "mod:toml"]
  explanationItems := ["mod:argparse", "mod:atlas_contract", "mod:atlas_fragment12", "mod:atlas_gate", "mod:atlas_general_gate", "mod:atlas_graph", "mod:atlas_impact", "mod:atlas_items", "mod:atlas_modes", "mod:atlas_premise", "mod:atlas_repair", "mod:atlas_toml", "mod:atlas_write", "mod:globmatch", "mod:hash", "mod:json", "mod:py", "mod:toml"]
  fnCount := 0
  itemCount := 18
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Rust conversion of atlas_remote_diff, gen_code_map, code_atlas core subset; differential-tested vs Python original"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 0, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 0, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only, shared Python-semantics helpers duplicated across tool crates pending dedup; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "213039713e468011239c1e5c63e96a18bb11a448c66fba16569af922ba2d7a2e"
  obligationCount := 5

theorem atlas_selfbind_src_lib_valid :
    Valid binding_src_lib "4532dc4f8f96a8f56b03f022cfb2707df42cbe9ff111ba4f0c10a13a44c6bfa8" "atlas_selfbind_src_lib_valid" 0 18 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_py : Binding where
  segment := "src_py"
  source := "crates/mizan-atlas-tools/src/py.rs"
  sha256 := "727c4c04bbd75de63ce874eb4a215c297f00da866ae612af14f44d4990dfeefe"
  cardSha256 := "f6d83b4e2f4af42c1821b86070676b6f4482b35bcd934c435c2b5b0a4be4963b"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_py_valid"
  items := ["fn:repr_str", "fn:repr_str_list", "fn:os_error", "fn:splitlines", "static:LOWER_MAP", "static:LOWER_CASED_RANGES", "static:LOWER_CASE_IGNORABLE_RANGES", "fn:lower_in_ranges", "fn:lower", "fn:char_prefix", "fn:char_len", "fn:isoformat_valid", "fn:days_in_month", "fn:civil_from_unix", "fn:now_unix", "fn:now_isoformat_utc", "fn:now_stamp_utc", "fn:expanduser", "fn:relpath", "fn:abspath", "fn:normalize"]
  explanationItems := ["fn:repr_str", "fn:repr_str_list", "fn:os_error", "fn:splitlines", "static:LOWER_MAP", "static:LOWER_CASED_RANGES", "static:LOWER_CASE_IGNORABLE_RANGES", "fn:lower_in_ranges", "fn:lower", "fn:char_prefix", "fn:char_len", "fn:isoformat_valid", "fn:days_in_month", "fn:civil_from_unix", "fn:now_unix", "fn:now_isoformat_utc", "fn:now_stamp_utc", "fn:expanduser", "fn:relpath", "fn:abspath", "fn:normalize"]
  fnCount := 18
  itemCount := 21
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Python-semantics helpers for atlas_remote_diff, gen_code_map, code_atlas: repr/OSError strings, splitlines, str.lower pinned to Unicode 15.0.0 (Python 3.12.3) generated tables + final-sigma rule, char slicing, approximate datetime.fromisoformat validation, UTC stamps, expanduser, lexical relpath/abspath/normalize; differential-tested vs Python original"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 0, std::process/process:: = 0, std::env/env:: = 4, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 0, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only. Declared limits in source: lower reverts post-Unicode-15.0 casing changes until spec upgrade under a new lock; isoformat_valid rejects week dates and compact forms; expanduser handles only ~ and ~/; relpath/abspath are lexical. Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "51bced78f2a26ee44b9060933c85078b0995f1cd32071628f673eda879c8c22d"
  obligationCount := 10

theorem atlas_selfbind_src_py_valid :
    Valid binding_src_py "727c4c04bbd75de63ce874eb4a215c297f00da866ae612af14f44d4990dfeefe" "atlas_selfbind_src_py_valid" 18 21 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_toml : Binding where
  segment := "src_toml"
  source := "crates/mizan-atlas-tools/src/toml.rs"
  sha256 := "7d46fe5a310d6286915d45eec034b81eaf7434373ba9cda757f595936fd2e5eb"
  cardSha256 := "aa517fa879333a294af3275c7c94298fad93aa915032d845a82f7044123d3013"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_toml_valid"
  items := ["enum:TomlValue", "fn:type_name", "fn:parse", "struct:Parser", "fn:peek", "fn:err", "fn:skip_ws_comments_newlines", "fn:skip_inline_ws", "fn:document", "fn:key_path", "fn:value", "fn:array", "fn:inline_table", "fn:basic_string", "fn:escape", "fn:literal_string", "fn:multiline_basic_string", "fn:multiline_literal_string", "fn:insert_path", "fn:parse_bare"]
  explanationItems := ["enum:TomlValue", "fn:type_name", "fn:parse", "struct:Parser", "fn:peek", "fn:err", "fn:skip_ws_comments_newlines", "fn:skip_inline_ws", "fn:document", "fn:key_path", "fn:value", "fn:array", "fn:inline_table", "fn:basic_string", "fn:escape", "fn:literal_string", "fn:multiline_basic_string", "fn:multiline_literal_string", "fn:insert_path", "fn:parse_bare"]
  fnCount := 18
  itemCount := 20
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Rust conversion of atlas_remote_diff, gen_code_map, code_atlas core subset; differential-tested vs Python original"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 0, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 2, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only, shared Python-semantics helpers duplicated across tool crates pending dedup; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "c3799f0b99e5c67cc6e2f65b662d5b334578ff7a836a84645fbb19a7519b0a90"
  obligationCount := 6

theorem atlas_selfbind_src_toml_valid :
    Valid binding_src_toml "7d46fe5a310d6286915d45eec034b81eaf7434373ba9cda757f595936fd2e5eb" "atlas_selfbind_src_toml_valid" 18 20 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_tests_atlas_cli : Binding where
  segment := "tests_atlas_cli"
  source := "crates/mizan-atlas-tools/tests/atlas_cli.rs"
  sha256 := "e68275b83847facad9ef992ecd832649cfca05b8426890f5bc6b2dc95a2914e8"
  cardSha256 := "898c781593c1dbcb125a33ed6e273c70e947069e120eca3e52be250f732b8d5d"
  level := "empirical-only"
  theoremName := "atlas_selfbind_tests_atlas_cli_valid"
  items := ["fn:fixture", "fn:run", "fn:stdout", "fn:depth_option_reaches_impact", "fn:top_option_reaches_similar", "fn:fuzz_limit_zero_is_rejected", "fn:bare_no_write_prints_report_without_writing", "fn:query_plus_write_prints_bare_report_and_writes", "fn:write_baseline_reports_real_file_count"]
  explanationItems := ["fn:fixture", "fn:run", "fn:stdout", "fn:depth_option_reaches_impact", "fn:top_option_reaches_similar", "fn:fuzz_limit_zero_is_rejected", "fn:bare_no_write_prints_report_without_writing", "fn:query_plus_write_prints_bare_report_and_writes", "fn:write_baseline_reports_real_file_count"]
  fnCount := 9
  itemCount := 9
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Atlas CLI regression tests (6) for the 2026-12-26 wiring fixes (int options, fuzz defaults, query+write, bare report, baseline count, empty dimensions)"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 6, std::process/process:: = 4, std::env/env:: = 2, Command:: = 1. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 7, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; executable tests/differential evidence only, correspondence not extracted; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "6e9a62a3b87d5e6534a3f4e4002ac876ebaf04814fecabedecd2b000c5b8122e"
  obligationCount := 6

theorem atlas_selfbind_tests_atlas_cli_valid :
    Valid binding_tests_atlas_cli "e68275b83847facad9ef992ecd832649cfca05b8426890f5bc6b2dc95a2914e8" "atlas_selfbind_tests_atlas_cli_valid" 9 9 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_tests_atlas_repair : Binding where
  segment := "tests_atlas_repair"
  source := "crates/mizan-atlas-tools/tests/atlas_repair.rs"
  sha256 := "538cff18ae7e2863f573f43d706ac0542a2c7fdf15b273fb09188566c6c6d838"
  cardSha256 := "8d9622127eefe1e7cfeb287de3059000b8b62895fe81670df62a7f37640c2786"
  level := "empirical-only"
  theoremName := "atlas_selfbind_tests_atlas_repair_valid"
  items := ["fn:honest_evidence", "fn:record", "fn:honest_record", "fn:honest_segment_passes_and_renders_calibration", "fn:planted_consistent_fabrication_rejected_by_rederivation", "fn:planted_tier_over_and_under_claim_rejected", "fn:planted_grade_without_theorem_rejected", "fn:planted_labels_and_ids_rejected", "fn:planted_duplicate_json_key_rejected", "fn:calibration_caps_saturated_and_clustered", "fn:semantic_identity_and_registry_duplicates", "fn:freshness_only_after_full_verify_and_bounded", "fn:gate_intersection_fail_closed", "fn:planted_decisive_bool_without_theorem_binding_rejected", "fn:planted_duplicate_points_do_not_mint_coverage"]
  explanationItems := ["fn:honest_evidence", "fn:record", "fn:honest_record", "fn:honest_segment_passes_and_renders_calibration", "fn:planted_consistent_fabrication_rejected_by_rederivation", "fn:planted_tier_over_and_under_claim_rejected", "fn:planted_grade_without_theorem_rejected", "fn:planted_labels_and_ids_rejected", "fn:planted_duplicate_json_key_rejected", "fn:calibration_caps_saturated_and_clustered", "fn:semantic_identity_and_registry_duplicates", "fn:freshness_only_after_full_verify_and_bounded", "fn:gate_intersection_fail_closed", "fn:planted_decisive_bool_without_theorem_binding_rejected", "fn:planted_duplicate_points_do_not_mint_coverage"]
  fnCount := 15
  itemCount := 15
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Planted-fault tests for Atlas repair closures (fabrication, tier inversion, banned labels, duplicate keys, saturation)"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 0, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 0, .expect( = 0, panic!( = 1, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "Tests only; no theorem claim; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "1434e5d9b3cedddbcb7231aff34f328a5bccd790c0012820ab5850124fce47ca"
  obligationCount := 7

theorem atlas_selfbind_tests_atlas_repair_valid :
    Valid binding_tests_atlas_repair "538cff18ae7e2863f573f43d706ac0542a2c7fdf15b273fb09188566c6c6d838" "atlas_selfbind_tests_atlas_repair_valid" 15 15 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_tests_ported_atlas_remote_diff : Binding where
  segment := "tests_ported_atlas_remote_diff"
  source := "crates/mizan-atlas-tools/tests/ported_atlas_remote_diff.rs"
  sha256 := "048626f415014c3442399e478d4e3865c5030b1b887d5a2f6f734953e0683464"
  cardSha256 := "f0256e39f8304d41cd639033b4c6d888ff46a551634ecf49e790535a0d3644be"
  level := "empirical-only"
  theoremName := "atlas_selfbind_tests_ported_atlas_remote_diff_valid"
  items := ["static:SEQ", "struct:Fixture", "fn:new", "fn:run", "fn:run_env", "fn:report", "fn:drop", "fn:readback_manifest", "fn:remote_doc", "fn:local_files_json", "fn:str_list", "fn:paths_of", "fn:count", "fn:classification_and_counts", "const:ATLAS_FIXTURE", "fn:differing_impact_and_proof_cards", "fn:verified_match", "fn:unverified_manifest_never_matches", "fn:structural_defects_raise", "fn:inconsistent_hash_evidence_raises", "fn:symlink_refused", "fn:fetch_traversal_and_moved_head", "fn:cli_exit_codes"]
  explanationItems := ["static:SEQ", "struct:Fixture", "fn:new", "fn:run", "fn:run_env", "fn:report", "fn:drop", "fn:readback_manifest", "fn:remote_doc", "fn:local_files_json", "fn:str_list", "fn:paths_of", "fn:count", "fn:classification_and_counts", "const:ATLAS_FIXTURE", "fn:differing_impact_and_proof_cards", "fn:verified_match", "fn:unverified_manifest_never_matches", "fn:structural_defects_raise", "fn:inconsistent_hash_evidence_raises", "fn:symlink_refused", "fn:fetch_traversal_and_moved_head", "fn:cli_exit_codes"]
  fnCount := 20
  itemCount := 23
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Ported atlas_remote_diff tests (9) from archived test_atlas_remote_diff.py, black-box CLI with fake connector"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 34, std::process/process:: = 4, std::env/env:: = 2, Command:: = 1. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 33, .expect( = 0, panic!( = 3, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; executable tests/differential evidence only, correspondence not extracted; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "9cf2353b2aff96fc15057660b88e72c1593ed42bb3d4e1151816f2e79b47846d"
  obligationCount := 6

theorem atlas_selfbind_tests_ported_atlas_remote_diff_valid :
    Valid binding_tests_ported_atlas_remote_diff "048626f415014c3442399e478d4e3865c5030b1b887d5a2f6f734953e0683464" "atlas_selfbind_tests_ported_atlas_remote_diff_valid" 20 23 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_atlas_general_gate : Binding where
  segment := "src_atlas_general_gate"
  source := "crates/mizan-atlas-tools/src/atlas_general_gate.rs"
  sha256 := "6fda394325a1ecdb67c6feb5a57f5f844ba229df9875b49a3abc948bf7b56474"
  cardSha256 := "986433c1f5d5d75de286a29f7e4bb0cf4e53f4dc2dce243642d90733680974ba"
  level := "empirical-only"
  theoremName := "atlas_selfbind_src_atlas_general_gate_valid"
  items := ["const:PATTERN_VERSION", "const:RULE_CONSTANTS", "const:TEST_LIKE_EXTENSIONS", "const:OTHER_LANGUAGE_TEST_EXTENSIONS", "struct:GateConfig", "fn:default", "fn:normalized_extensions", "fn:validate", "fn:fingerprint", "fn:field", "fn:set_field", "enum:FindingKind", "fn:as_str", "struct:Finding", "struct:ManifestEntry", "struct:Manifest", "fn:compute_anchor", "fn:try_new", "fn:new", "fn:verify_internal", "fn:to_canonical_string", "fn:escape", "struct:ScanReport", "struct:DoctestCandidate", "struct:ParserTestEntry", "fn:passed", "fn:passed_except_test_denominator", "fn:passed_except_findings", "fn:findings_hash", "fn:count_kind", "struct:VerifyReport", "fn:passed", "fn:test_like_stem", "fn:unscanned_test_like", "fn:unescape_config_keys", "struct:TomlAssign", "enum:TomlValue", "fn:toml_assignments", "struct:P", "fn:peek", "fn:bump", "fn:skip_ws", "fn:parse_string", "fn:parse_keypath", "fn:parse_value", "fn:config_suppression_reason", "fn:is_in_root_cargo_config", "fn:is_config_candidate", "fn:decode_source", "fn:utf16", "fn:utf32", "fn:is_proof_card", "fn:target_test_like", "fn:join_normalized_id", "fn:external_mod_candidates", "fn:scan_tree", "enum:Class", "struct:Walked", "fn:conventional_root", "fn:contexts_for", "fn:root_files_for", "fn:verify_tree", "fn:relative_id", "enum:Lang", "fn:lang_of", "struct:Lexed", "fn:lex", "fn:line_of", "fn:is_ident", "fn:find_all", "fn:placeholder_after", "fn:placeholder_in", "fn:reason_ok", "const:TRIVIAL", "fn:reason_name_ok", "fn:reason_value_ok", "fn:matching_delim", "fn:matching_brace", "fn:split_args", "fn:squeeze_member_spacing", "fn:classify_body", "fn:is_noop_stmt", "fn:js_runner_aliases", "fn:count_tests_in_source", "fn:reason_near_fn", "fn:scan_source", "type:Push", "fn:python_call_reason_ok", "fn:python_skip_aliases", "fn:python_importorskip_aliases", "fn:scan_python", "fn:is_python_literal_assign", "fn:js_normalized", "fn:scan_js", "fn:js_callback_kind", "const:PRINT", "fn:params_of", "fn:is_done_call", "fn:body_kind", "fn:scan_go", "struct:ExternalMod", "struct:MacroScanned", "struct:RustTestEntry", "struct:IncludeRef", "struct:RustScan", "enum:TokKind", "struct:Tok", "fn:is_punct", "fn:is_ident", "fn:display_name", "const:KEYWORDS", "fn:is_ident_start", "fn:tokenize_rust", "fn:scan_char_literal", "fn:scan_escape", "fn:matching_tok", "fn:check_delimiter_balance", "fn:split_tok_args", "fn:cfg_is_test", "fn:check", "fn:cfg_tok_value", "fn:parse", "struct:Attr", "fn:last", "fn:is_exact", "fn:parse_attr_content", "struct:ItemAttrs", "fn:attr_reason_text", "fn:reason_text_ok", "fn:eval_attrs", "fn:contains_test_attr", "enum:BodyKind", "fn:is_literal_toks", "enum:AliasKind", "struct:PrintAlias", "type:PrintAliases", "struct:MacroDef", "fn:simple", "type:MacroDefs", "type:ClosureDefs", "fn:alias_kind_str", "fn:alias_kind_from_str", "fn:body_kind_str", "fn:body_kind_from_str", "fn:tok_kind_byte", "fn:macro_def_encode", "fn:macro_def_decode", "fn:take_field", "fn:transform_registry_super", "fn:attr_dead_at", "fn:attr_name_at", "const:DIRECT_PRINT_MACROS", "const:WRITE_FMT_MACROS", "struct:UseLeaf", "fn:parse_use_leaves", "fn:parse_tree", "fn:resolve_use_leaf", "fn:apply_use_leaves", "fn:apply_module_aliases", "fn:extern_crate_self_name", "struct:ItemListInfo", "fn:eval_const_toks", "fn:apply_use_const_macro", "fn:collect_item_list", "fn:split_top_level", "fn:combine_body_kinds", "fn:macro_def", "fn:split_stmts", "fn:let_binding", "fn:is_std_handle_toks", "fn:path_segments", "fn:is_stdout_fn_path", "fn:handle", "fn:top_level_cast", "fn:macro_invocation_path", "fn:macro_pattern_matches", "fn:tok_eq", "fn:group_end", "fn:ends", "fn:reps", "fn:macro_invocation_kind", "fn:is_exit_call_toks", "fn:is_stdout_write_call_toks", "fn:is_print_macro_toks", "fn:is_ok_unit_toks", "fn:literal_bool_toks", "fn:closure_kind_toks", "fn:unknown_macro_kind", "fn:classify_stmt", "fn:classify_body_full", "fn:classify_body_toks", "enum:Ast", "struct:MatchArm", "struct:AstParser", "fn:new", "fn:peek", "fn:peek_at", "fn:bump", "fn:at_punct", "fn:at_ident", "fn:eat_punct", "fn:eat_ident", "fn:parse_seq", "fn:parse_attrs", "fn:parse_block_ast", "fn:skip_to_semi", "fn:parse_stmt", "fn:parse_stmt_inner", "fn:parse_fn_def", "fn:parse_mod_def", "fn:parse_impl_def", "fn:parse_let", "fn:pattern_binding_names", "fn:param_binding_names", "fn:parse_expr", "fn:binary_op", "fn:parse_binary", "fn:skip_type", "fn:parse_unary", "fn:parse_postfix", "fn:parse_call_args", "fn:parse_cond", "fn:parse_cond_expr", "fn:parse_primary", "fn:parse_closure", "fn:parse_if", "fn:parse_while", "fn:parse_for", "fn:parse_match", "fn:parse_match_arms", "fn:parse_path_expr", "fn:is_empty_iter_toks", "struct:Quality", "fn:merge", "fn:reason", "fn:undecidable", "struct:AstScope", "fn:empty", "fn:snapshot", "fn:snapshot_closure", "struct:GlobClearance", "fn:unknown", "struct:ImportShadowSets", "fn:import_shadow_sets", "fn:apply_import_shadow", "fn:module_glob_clearance_toks", "fn:module_glob_clearance_ast", "fn:scan", "fn:ast_has_candidate", "enum:ConstVal", "fn:const_val_encode", "fn:const_val_decode", "fn:take_len", "fn:take_items", "fn:const_number", "fn:const_as_f64", "fn:const_compare", "fn:const_eq", "fn:const_lookup", "type:HelperCacheKey", "static:RECURSION_CUTS", "static:HELPER_CACHE", "fn:body_referenced_names", "static:MEMO", "fn:body_reachable_helper_keys", "static:MEMO", "fn:scope_registry_fingerprint", "static:FP_MEMO", "fn:helper_cache_key", "fn:helper_cache_pins", "static:EVAL_STATE", "fn:eval_const", "fn:eval_const_inner", "fn:eval_block_const", "fn:eval_binary_op", "fn:cond_decidable", "fn:is_black_box_call", "fn:is_literal_ast", "fn:leaf_single_ident", "fn:expr_runtime_decided", "fn:ast_same_shape", "fn:cond_runtime_decided", "fn:cond_literal_true", "fn:expr_computed_literal", "fn:operand_decided", "fn:assert_arg_decided", "fn:const_int", "fn:resolve_identity_alias", "fn:clear_identity_alias", "fn:normalized_form", "fn:arith_bounds", "fn:comparison_pattern_decided", "fn:is_known_std_method", "fn:is_query_method", "fn:effective_call_path", "fn:pure_call_provenance", "fn:expr_const_derived", "fn:is_std_state_shape", "fn:iter_provably_empty", "fn:forged_assertion_message_toks", "fn:provenance_glob_blocked", "fn:ast_same_tokens", "fn:expr_const_containing", "fn:body_const_value", "fn:resolved_call_body", "fn:call_provenance", "fn:operation_base_provenance", "fn:method_provenance", "fn:expr_provenance", "fn:proven_bool", "fn:could_always_pass_const", "fn:could_always_fail_const", "fn:cond_provenance", "fn:iter_provenance", "fn:assert_provenance_decided", "fn:undecided_element", "fn:cond_undecided_reason", "fn:scrut_head_name", "fn:pattern_head_name", "fn:pattern_matches_scrut", "fn:pattern_matches_value", "fn:pattern_irrefutable", "fn:bind_pattern_value", "fn:bind_pattern_unknown", "fn:bind_pattern_runtime", "fn:bind_pattern_provenance", "fn:bind_pattern_scrut", "fn:poison_branch", "fn:register_const_items", "fn:apply_use_scope", "const:ASSERT_FAMILY", "fn:register_mod_scope", "fn:analyze_seq", "fn:merge_let_paths", "fn:invalidate_mut_refs", "fn:analyze_ast", "fn:analyze_call_arg", "fn:leaf_path", "fn:analyze_call", "fn:analyze_macro_call", "enum:QualityVerdict", "fn:as_str", "fn:quality_verdict", "fn:ast_quality_body", "fn:ast_quality_doctest", "struct:RustEnv", "struct:ItemCtx", "fn:default_for_doc", "fn:collect_use_shadow", "fn:doctest_info_class", "fn:doctest_info_has", "fn:process_doc_group", "fn:scan_body_macro_rules", "fn:dead_or_ctx", "fn:collect_helper_fns", "fn:walk", "fn:parse_items", "fn:try_parse_macro_invocation", "fn:macro_definition_honest_fns", "fn:scan_macro_token_tree", "fn:skip_generic_item", "fn:parse_fn_item", "fn:initial_crate_path", "fn:scan_rust_source", "fn:scan_rust_source_ctx", "const:ORACLE_GUARD_ENV", "struct:OracleConfig", "fn:default", "const:MIR_FLAGS", "const:MIR_RUSTC_ALLOWLIST", "const:MIR_SIZE_CAP", "struct:MirFn", "fn:mir_strip_generics", "fn:mir_callee", "fn:mir_line_recognized", "fn:mir_parse", "struct:RawFn", "fn:finish", "enum:MirCallClass", "fn:mir_classify_call", "fn:mir_evaluate_text", "fn:mir_resolve", "struct:OracleTarget", "struct:OracleReport", "fn:oracle_check_duplicate_ids", "fn:oracle_compare_snapshot", "fn:file_type_name", "fn:safe_read_regular", "fn:oracle_snapshot_read", "struct:TreeFingerprint", "fn:oracle_tree_fingerprint", "const:EXCLUDED_DIRS", "fn:tree_diff", "fn:oracle_base_candidates", "struct:OracleIsolation", "fn:drop", "fn:oracle_isolation_create", "struct:OracleLock", "fn:drop", "fn:oracle_lock_acquire", "fn:oracle_ancestor_gate", "fn:oracle_ancestor_gate", "struct:OracleToolchain", "fn:sibling_tool", "fn:oracle_toolchain", "fn:oracle_child_env", "fn:oracle_isolation_config_guard", "const:CARGO_GENERATED", "fn:oracle_run", "fn:oracle_run_env", "enum:Json", "fn:get", "fn:as_str", "fn:as_arr", "fn:as_bool", "fn:parse_json", "fn:parse", "fn:skip_ws", "fn:manifest_target_flags", "fn:oracle_doctest_listing_ids", "fn:oracle_doctest_results", "fn:oracle_listing_ids", "fn:oracle_containment", "const:EXCLUDED", "fn:toml_section_paths", "fn:workspace_manifest_violations", "fn:decode_key", "fn:split_dotted", "struct:ManifestDep", "fn:manifest_dependency_decls", "struct:Partial", "fn:inherited_package_fields", "fn:suppressed_discovery_keys", "fn:lock_registry_names", "fn:hash_file_optional", "struct:SeedFile", "struct:SeedPlan", "fn:index_cache_shard", "fn:oracle_seed_validate", "fn:oracle_seed_check_lock", "fn:oracle_seed_install", "fn:normalised_metadata_sha256", "fn:oracle_list_tests", "fn:oracle_list_tests_isolated", "struct:DeclaredDep", "fn:describe", "fn:metadata_declared_deps", "const:EXEC_MUTANT_OPERATOR_VERSION", "const:EXEC_MUTANT_CAP_DEFAULT", "const:EXEC_COVERAGE_FLAGS", "const:EXEC_TIMEOUT_SECS_FROZEN", "const:EXEC_MUTANT_CAP_FROZEN", "const:EXEC_CANDIDATE_CAP", "const:EXEC_COVERAGE_ARTIFACT_CAP", "const:EXEC_REASON_STRINGS", "const:EXEC_TRACE_RULE", "const:EXEC_DEPENDENCE_RULE", "const:EXEC_SCOPE_RULE", "struct:ExecCreditConfig", "fn:default", "struct:ExecAssertVerdict", "struct:ExecCreditReport", "fn:passed", "fn:credited_ids", "fn:loud_ids", "enum:XKind", "struct:XTok", "fn:x_scan", "fn:x_match", "struct:ExecCandidate", "struct:MutantSite", "struct:ExecFnInfo", "struct:CutSite", "const:EXEC_ASSERT_KINDS", "const:EXEC_PANIC_KINDS", "const:EXEC_KNOWN_MACROS", "fn:exec_renames", "struct:ExecMeta", "fn:exec_use_aliases", "fn:parse_item", "fn:exec_meta_collect", "enum:ExecFileClass", "fn:exec_refs_dependent", "fn:exec_fn_dependence", "fn:exec_dependence_basis", "fn:exec_extract", "struct:Inv", "fn:exec_tree_hash", "fn:walk", "fn:exec_copy_tree", "struct:ExecRun", "fn:exec_run", "fn:exec_parse_coverage", "struct:CoverageSegments", "fn:exec_coverage_segments", "fn:exec_segment_positive", "fn:exec_panic_locations", "fn:exec_normalise_path", "fn:exec_exact_file", "fn:exec_snapshot", "fn:walk", "fn:exec_check_snapshot", "fn:exec_chmod_tree", "fn:walk", "fn:exec_chmod_tree", "fn:exec_wipe_dir", "fn:exec_hide_sources", "fn:walk", "fn:exec_restore_sources", "fn:exec_loud_candidate", "fn:exec_sha256_hex", "const:K", "fn:exec_credit_check", "fn:collect", "static:EXEC_COUNTER", "struct:ExecOutcome", "fn:exec_scope_from_invocations", "struct:ExecProbePlan", "fn:exec_top_segments", "fn:exec_perturbations", "fn:exec_probe_plan", "type:CallHit", "fn:exec_credit_inner", "struct:State", "mod:tests", "fn:cfg", "fn:kinds", "fn:root11_attempt2_probe_plan_rev_and_enum", "fn:root11_trace_authority_constants_exact", "fn:root10_completion3_scope_invocation_parser_exact", "fn:mir_evaluate_synthetic_root8", "fn:planted_silent_cases_detected", "fn:honest_fixture_zero_false", "fn:string_and_comment_mentions_are_not_findings", "static:COUNTER", "fn:temp_tree", "fn:write", "fn:manifest_sorted_anchor_and_tamper_add_remove_modify", "fn:coordinated_rewrite_needs_external_anchor", "fn:config_fingerprint_stable_and_sensitive", "fn:symlink_oversized_and_truncation_fail_loudly", "fn:excluded_dirs_and_extensions_bound_the_denominator", "fn:evasion_spellings_and_markers_detected", "fn:honest_reason_forms_zero_false", "fn:denominator_shrinkage_fails_passed", "fn:fingerprint_injective_and_manifest_conflict_errors", "fn:manifest_new_panics_on_conflicting_duplicates", "fn:reattack2_source_evasions_detected", "fn:reattack2_denominator_and_config_named", "fn:reattack3_source_evasions_and_honest_pairs", "fn:reattack3_denominator_config_and_encoding", "fn:utf16_bytes", "fn:reattack4_source_evasions_and_honest_pairs", "fn:reattack4_denominator_and_config_named", "fn:parser_root_flip_fixtures_f01_f30", "fn:macro_scan_flip_fixtures_f31_f40", "fn:leading_colon_attr_flip_fixture_f41", "fn:renamed_print_and_writeln_flip_fixture_f42", "fn:ignored_no_credit_flip_fixture_f43", "fn:trivial_reason_declared_flip_fixture_f44", "fn:scan_root_from_env"]
  explanationItems := ["const:PATTERN_VERSION", "const:RULE_CONSTANTS", "const:TEST_LIKE_EXTENSIONS", "const:OTHER_LANGUAGE_TEST_EXTENSIONS", "struct:GateConfig", "fn:default", "fn:normalized_extensions", "fn:validate", "fn:fingerprint", "fn:field", "fn:set_field", "enum:FindingKind", "fn:as_str", "struct:Finding", "struct:ManifestEntry", "struct:Manifest", "fn:compute_anchor", "fn:try_new", "fn:new", "fn:verify_internal", "fn:to_canonical_string", "fn:escape", "struct:ScanReport", "struct:DoctestCandidate", "struct:ParserTestEntry", "fn:passed", "fn:passed_except_test_denominator", "fn:passed_except_findings", "fn:findings_hash", "fn:count_kind", "struct:VerifyReport", "fn:passed", "fn:test_like_stem", "fn:unscanned_test_like", "fn:unescape_config_keys", "struct:TomlAssign", "enum:TomlValue", "fn:toml_assignments", "struct:P", "fn:peek", "fn:bump", "fn:skip_ws", "fn:parse_string", "fn:parse_keypath", "fn:parse_value", "fn:config_suppression_reason", "fn:is_in_root_cargo_config", "fn:is_config_candidate", "fn:decode_source", "fn:utf16", "fn:utf32", "fn:is_proof_card", "fn:target_test_like", "fn:join_normalized_id", "fn:external_mod_candidates", "fn:scan_tree", "enum:Class", "struct:Walked", "fn:conventional_root", "fn:contexts_for", "fn:root_files_for", "fn:verify_tree", "fn:relative_id", "enum:Lang", "fn:lang_of", "struct:Lexed", "fn:lex", "fn:line_of", "fn:is_ident", "fn:find_all", "fn:placeholder_after", "fn:placeholder_in", "fn:reason_ok", "const:TRIVIAL", "fn:reason_name_ok", "fn:reason_value_ok", "fn:matching_delim", "fn:matching_brace", "fn:split_args", "fn:squeeze_member_spacing", "fn:classify_body", "fn:is_noop_stmt", "fn:js_runner_aliases", "fn:count_tests_in_source", "fn:reason_near_fn", "fn:scan_source", "type:Push", "fn:python_call_reason_ok", "fn:python_skip_aliases", "fn:python_importorskip_aliases", "fn:scan_python", "fn:is_python_literal_assign", "fn:js_normalized", "fn:scan_js", "fn:js_callback_kind", "const:PRINT", "fn:params_of", "fn:is_done_call", "fn:body_kind", "fn:scan_go", "struct:ExternalMod", "struct:MacroScanned", "struct:RustTestEntry", "struct:IncludeRef", "struct:RustScan", "enum:TokKind", "struct:Tok", "fn:is_punct", "fn:is_ident", "fn:display_name", "const:KEYWORDS", "fn:is_ident_start", "fn:tokenize_rust", "fn:scan_char_literal", "fn:scan_escape", "fn:matching_tok", "fn:check_delimiter_balance", "fn:split_tok_args", "fn:cfg_is_test", "fn:check", "fn:cfg_tok_value", "fn:parse", "struct:Attr", "fn:last", "fn:is_exact", "fn:parse_attr_content", "struct:ItemAttrs", "fn:attr_reason_text", "fn:reason_text_ok", "fn:eval_attrs", "fn:contains_test_attr", "enum:BodyKind", "fn:is_literal_toks", "enum:AliasKind", "struct:PrintAlias", "type:PrintAliases", "struct:MacroDef", "fn:simple", "type:MacroDefs", "type:ClosureDefs", "fn:alias_kind_str", "fn:alias_kind_from_str", "fn:body_kind_str", "fn:body_kind_from_str", "fn:tok_kind_byte", "fn:macro_def_encode", "fn:macro_def_decode", "fn:take_field", "fn:transform_registry_super", "fn:attr_dead_at", "fn:attr_name_at", "const:DIRECT_PRINT_MACROS", "const:WRITE_FMT_MACROS", "struct:UseLeaf", "fn:parse_use_leaves", "fn:parse_tree", "fn:resolve_use_leaf", "fn:apply_use_leaves", "fn:apply_module_aliases", "fn:extern_crate_self_name", "struct:ItemListInfo", "fn:eval_const_toks", "fn:apply_use_const_macro", "fn:collect_item_list", "fn:split_top_level", "fn:combine_body_kinds", "fn:macro_def", "fn:split_stmts", "fn:let_binding", "fn:is_std_handle_toks", "fn:path_segments", "fn:is_stdout_fn_path", "fn:handle", "fn:top_level_cast", "fn:macro_invocation_path", "fn:macro_pattern_matches", "fn:tok_eq", "fn:group_end", "fn:ends", "fn:reps", "fn:macro_invocation_kind", "fn:is_exit_call_toks", "fn:is_stdout_write_call_toks", "fn:is_print_macro_toks", "fn:is_ok_unit_toks", "fn:literal_bool_toks", "fn:closure_kind_toks", "fn:unknown_macro_kind", "fn:classify_stmt", "fn:classify_body_full", "fn:classify_body_toks", "enum:Ast", "struct:MatchArm", "struct:AstParser", "fn:new", "fn:peek", "fn:peek_at", "fn:bump", "fn:at_punct", "fn:at_ident", "fn:eat_punct", "fn:eat_ident", "fn:parse_seq", "fn:parse_attrs", "fn:parse_block_ast", "fn:skip_to_semi", "fn:parse_stmt", "fn:parse_stmt_inner", "fn:parse_fn_def", "fn:parse_mod_def", "fn:parse_impl_def", "fn:parse_let", "fn:pattern_binding_names", "fn:param_binding_names", "fn:parse_expr", "fn:binary_op", "fn:parse_binary", "fn:skip_type", "fn:parse_unary", "fn:parse_postfix", "fn:parse_call_args", "fn:parse_cond", "fn:parse_cond_expr", "fn:parse_primary", "fn:parse_closure", "fn:parse_if", "fn:parse_while", "fn:parse_for", "fn:parse_match", "fn:parse_match_arms", "fn:parse_path_expr", "fn:is_empty_iter_toks", "struct:Quality", "fn:merge", "fn:reason", "fn:undecidable", "struct:AstScope", "fn:empty", "fn:snapshot", "fn:snapshot_closure", "struct:GlobClearance", "fn:unknown", "struct:ImportShadowSets", "fn:import_shadow_sets", "fn:apply_import_shadow", "fn:module_glob_clearance_toks", "fn:module_glob_clearance_ast", "fn:scan", "fn:ast_has_candidate", "enum:ConstVal", "fn:const_val_encode", "fn:const_val_decode", "fn:take_len", "fn:take_items", "fn:const_number", "fn:const_as_f64", "fn:const_compare", "fn:const_eq", "fn:const_lookup", "type:HelperCacheKey", "static:RECURSION_CUTS", "static:HELPER_CACHE", "fn:body_referenced_names", "static:MEMO", "fn:body_reachable_helper_keys", "static:MEMO", "fn:scope_registry_fingerprint", "static:FP_MEMO", "fn:helper_cache_key", "fn:helper_cache_pins", "static:EVAL_STATE", "fn:eval_const", "fn:eval_const_inner", "fn:eval_block_const", "fn:eval_binary_op", "fn:cond_decidable", "fn:is_black_box_call", "fn:is_literal_ast", "fn:leaf_single_ident", "fn:expr_runtime_decided", "fn:ast_same_shape", "fn:cond_runtime_decided", "fn:cond_literal_true", "fn:expr_computed_literal", "fn:operand_decided", "fn:assert_arg_decided", "fn:const_int", "fn:resolve_identity_alias", "fn:clear_identity_alias", "fn:normalized_form", "fn:arith_bounds", "fn:comparison_pattern_decided", "fn:is_known_std_method", "fn:is_query_method", "fn:effective_call_path", "fn:pure_call_provenance", "fn:expr_const_derived", "fn:is_std_state_shape", "fn:iter_provably_empty", "fn:forged_assertion_message_toks", "fn:provenance_glob_blocked", "fn:ast_same_tokens", "fn:expr_const_containing", "fn:body_const_value", "fn:resolved_call_body", "fn:call_provenance", "fn:operation_base_provenance", "fn:method_provenance", "fn:expr_provenance", "fn:proven_bool", "fn:could_always_pass_const", "fn:could_always_fail_const", "fn:cond_provenance", "fn:iter_provenance", "fn:assert_provenance_decided", "fn:undecided_element", "fn:cond_undecided_reason", "fn:scrut_head_name", "fn:pattern_head_name", "fn:pattern_matches_scrut", "fn:pattern_matches_value", "fn:pattern_irrefutable", "fn:bind_pattern_value", "fn:bind_pattern_unknown", "fn:bind_pattern_runtime", "fn:bind_pattern_provenance", "fn:bind_pattern_scrut", "fn:poison_branch", "fn:register_const_items", "fn:apply_use_scope", "const:ASSERT_FAMILY", "fn:register_mod_scope", "fn:analyze_seq", "fn:merge_let_paths", "fn:invalidate_mut_refs", "fn:analyze_ast", "fn:analyze_call_arg", "fn:leaf_path", "fn:analyze_call", "fn:analyze_macro_call", "enum:QualityVerdict", "fn:as_str", "fn:quality_verdict", "fn:ast_quality_body", "fn:ast_quality_doctest", "struct:RustEnv", "struct:ItemCtx", "fn:default_for_doc", "fn:collect_use_shadow", "fn:doctest_info_class", "fn:doctest_info_has", "fn:process_doc_group", "fn:scan_body_macro_rules", "fn:dead_or_ctx", "fn:collect_helper_fns", "fn:walk", "fn:parse_items", "fn:try_parse_macro_invocation", "fn:macro_definition_honest_fns", "fn:scan_macro_token_tree", "fn:skip_generic_item", "fn:parse_fn_item", "fn:initial_crate_path", "fn:scan_rust_source", "fn:scan_rust_source_ctx", "const:ORACLE_GUARD_ENV", "struct:OracleConfig", "fn:default", "const:MIR_FLAGS", "const:MIR_RUSTC_ALLOWLIST", "const:MIR_SIZE_CAP", "struct:MirFn", "fn:mir_strip_generics", "fn:mir_callee", "fn:mir_line_recognized", "fn:mir_parse", "struct:RawFn", "fn:finish", "enum:MirCallClass", "fn:mir_classify_call", "fn:mir_evaluate_text", "fn:mir_resolve", "struct:OracleTarget", "struct:OracleReport", "fn:oracle_check_duplicate_ids", "fn:oracle_compare_snapshot", "fn:file_type_name", "fn:safe_read_regular", "fn:oracle_snapshot_read", "struct:TreeFingerprint", "fn:oracle_tree_fingerprint", "const:EXCLUDED_DIRS", "fn:tree_diff", "fn:oracle_base_candidates", "struct:OracleIsolation", "fn:drop", "fn:oracle_isolation_create", "struct:OracleLock", "fn:drop", "fn:oracle_lock_acquire", "fn:oracle_ancestor_gate", "fn:oracle_ancestor_gate", "struct:OracleToolchain", "fn:sibling_tool", "fn:oracle_toolchain", "fn:oracle_child_env", "fn:oracle_isolation_config_guard", "const:CARGO_GENERATED", "fn:oracle_run", "fn:oracle_run_env", "enum:Json", "fn:get", "fn:as_str", "fn:as_arr", "fn:as_bool", "fn:parse_json", "fn:parse", "fn:skip_ws", "fn:manifest_target_flags", "fn:oracle_doctest_listing_ids", "fn:oracle_doctest_results", "fn:oracle_listing_ids", "fn:oracle_containment", "const:EXCLUDED", "fn:toml_section_paths", "fn:workspace_manifest_violations", "fn:decode_key", "fn:split_dotted", "struct:ManifestDep", "fn:manifest_dependency_decls", "struct:Partial", "fn:inherited_package_fields", "fn:suppressed_discovery_keys", "fn:lock_registry_names", "fn:hash_file_optional", "struct:SeedFile", "struct:SeedPlan", "fn:index_cache_shard", "fn:oracle_seed_validate", "fn:oracle_seed_check_lock", "fn:oracle_seed_install", "fn:normalised_metadata_sha256", "fn:oracle_list_tests", "fn:oracle_list_tests_isolated", "struct:DeclaredDep", "fn:describe", "fn:metadata_declared_deps", "const:EXEC_MUTANT_OPERATOR_VERSION", "const:EXEC_MUTANT_CAP_DEFAULT", "const:EXEC_COVERAGE_FLAGS", "const:EXEC_TIMEOUT_SECS_FROZEN", "const:EXEC_MUTANT_CAP_FROZEN", "const:EXEC_CANDIDATE_CAP", "const:EXEC_COVERAGE_ARTIFACT_CAP", "const:EXEC_REASON_STRINGS", "const:EXEC_TRACE_RULE", "const:EXEC_DEPENDENCE_RULE", "const:EXEC_SCOPE_RULE", "struct:ExecCreditConfig", "fn:default", "struct:ExecAssertVerdict", "struct:ExecCreditReport", "fn:passed", "fn:credited_ids", "fn:loud_ids", "enum:XKind", "struct:XTok", "fn:x_scan", "fn:x_match", "struct:ExecCandidate", "struct:MutantSite", "struct:ExecFnInfo", "struct:CutSite", "const:EXEC_ASSERT_KINDS", "const:EXEC_PANIC_KINDS", "const:EXEC_KNOWN_MACROS", "fn:exec_renames", "struct:ExecMeta", "fn:exec_use_aliases", "fn:parse_item", "fn:exec_meta_collect", "enum:ExecFileClass", "fn:exec_refs_dependent", "fn:exec_fn_dependence", "fn:exec_dependence_basis", "fn:exec_extract", "struct:Inv", "fn:exec_tree_hash", "fn:walk", "fn:exec_copy_tree", "struct:ExecRun", "fn:exec_run", "fn:exec_parse_coverage", "struct:CoverageSegments", "fn:exec_coverage_segments", "fn:exec_segment_positive", "fn:exec_panic_locations", "fn:exec_normalise_path", "fn:exec_exact_file", "fn:exec_snapshot", "fn:walk", "fn:exec_check_snapshot", "fn:exec_chmod_tree", "fn:walk", "fn:exec_chmod_tree", "fn:exec_wipe_dir", "fn:exec_hide_sources", "fn:walk", "fn:exec_restore_sources", "fn:exec_loud_candidate", "fn:exec_sha256_hex", "const:K", "fn:exec_credit_check", "fn:collect", "static:EXEC_COUNTER", "struct:ExecOutcome", "fn:exec_scope_from_invocations", "struct:ExecProbePlan", "fn:exec_top_segments", "fn:exec_perturbations", "fn:exec_probe_plan", "type:CallHit", "fn:exec_credit_inner", "struct:State", "mod:tests", "fn:cfg", "fn:kinds", "fn:root11_attempt2_probe_plan_rev_and_enum", "fn:root11_trace_authority_constants_exact", "fn:root10_completion3_scope_invocation_parser_exact", "fn:mir_evaluate_synthetic_root8", "fn:planted_silent_cases_detected", "fn:honest_fixture_zero_false", "fn:string_and_comment_mentions_are_not_findings", "static:COUNTER", "fn:temp_tree", "fn:write", "fn:manifest_sorted_anchor_and_tamper_add_remove_modify", "fn:coordinated_rewrite_needs_external_anchor", "fn:config_fingerprint_stable_and_sensitive", "fn:symlink_oversized_and_truncation_fail_loudly", "fn:excluded_dirs_and_extensions_bound_the_denominator", "fn:evasion_spellings_and_markers_detected", "fn:honest_reason_forms_zero_false", "fn:denominator_shrinkage_fails_passed", "fn:fingerprint_injective_and_manifest_conflict_errors", "fn:manifest_new_panics_on_conflicting_duplicates", "fn:reattack2_source_evasions_detected", "fn:reattack2_denominator_and_config_named", "fn:reattack3_source_evasions_and_honest_pairs", "fn:reattack3_denominator_config_and_encoding", "fn:utf16_bytes", "fn:reattack4_source_evasions_and_honest_pairs", "fn:reattack4_denominator_and_config_named", "fn:parser_root_flip_fixtures_f01_f30", "fn:macro_scan_flip_fixtures_f31_f40", "fn:leading_colon_attr_flip_fixture_f41", "fn:renamed_print_and_writeln_flip_fixture_f42", "fn:ignored_no_credit_flip_fixture_f43", "fn:trivial_reason_declared_flip_fixture_f44", "fn:scan_root_from_env"]
  fnCount := 439
  itemCount := 561
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Atlas general gate library (15384 lines, pattern v11, 187 inline tests): std-only silent-green/denominator scanner; Rust via tokenizer+item/attribute/body parser, py/js/ts/go lexical only; denominator manifest with SHA-256 ids+hash-chain anchor, config/rule fingerprint, hermetic rustc/libtest oracle comparison (scan_tree/verify_tree/scan_rust_source/oracle_*); rung10 expansion 2026-12-28: denominator item 24 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json)"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 405, std::process/process:: = 48, std::env/env:: = 22, Command:: = 6. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 31, .expect( = 7, panic!( = 4, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model of scanner logic verified: lean/AtlasSelfBind.lean binds this segment's fingerprint/items/obligation count at model level only, proves nothing about scanner logic; macro expansion not done (declared blind spots: macro discard/transform, test generation without test tokens); non-Rust languages lexical only, other languages unscanned=fail; proof-card rename escape caught only by anchor/pin+tests_seen review (declared refutation); binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11"
  contractSha256 := "12e45cbd998f18ae36ac3a484b6867c2b5312a295e5a2aeb02b091d71b21c100"
  obligationCount := 8

theorem atlas_selfbind_src_atlas_general_gate_valid :
    Valid binding_src_atlas_general_gate "6fda394325a1ecdb67c6feb5a57f5f844ba229df9875b49a3abc948bf7b56474" "atlas_selfbind_src_atlas_general_gate_valid" 439 561 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_bin_atlas_general_gate : Binding where
  segment := "src_bin_atlas_general_gate"
  source := "crates/mizan-atlas-tools/src/bin/atlas_general_gate.rs"
  sha256 := "c8dadbe55283d532f3e8c3a906e42b7c818a1fa562e5dc22c4f63c7c33c5c4be"
  cardSha256 := "b1b5ce992dafbeb01742bb2552d8ed171f4c4662ff1af6960d7f3324268de63d"
  level := "interface-only"
  theoremName := "atlas_selfbind_src_bin_atlas_general_gate_valid"
  items := ["const:USAGE", "struct:Args", "enum:Parsed", "fn:parse_args", "fn:one_line", "fn:suppressed_root", "fn:run", "fn:main", "mod:root12_cli_tests", "fn:root12_fragment_flag_parses_exec_flag_still_diagnostic"]
  explanationItems := ["const:USAGE", "struct:Args", "enum:Parsed", "fn:parse_args", "fn:one_line", "fn:suppressed_root", "fn:run", "fn:main", "mod:root12_cli_tests", "fn:root12_fragment_flag_parses_exec_flag_still_diagnostic"]
  fnCount := 6
  itemCount := 10
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "CLI wiring for atlas_general_gate library: --root/--anchor/--fingerprint/--macro-pin/--oracle/--oracle-index-seed flags (index-seed wiring added rung10: lib had the field, bin did not compile without it), exit 0 only if scan passed AND anchor/fingerprint match AND macro-pin multiset exact; rung10 expansion 2026-12-28: denominator item 25 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json)"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 0, std::process/process:: = 2, std::env/env:: = 2, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 0, .expect( = 0, panic!( = 3, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "Thin CLI shell over library; no Lean model of CLI logic (AtlasSelfBind model-level binding only); correctness rests entirely on library+CLI tests; declared blind spots inherited (no macro expansion); binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11"
  contractSha256 := "99c153c562daf142a4390d97d2bf2ecf820d61b51fe959e3bbff1089a7e9972e"
  obligationCount := 4

theorem atlas_selfbind_src_bin_atlas_general_gate_valid :
    Valid binding_src_bin_atlas_general_gate "c8dadbe55283d532f3e8c3a906e42b7c818a1fa562e5dc22c4f63c7c33c5c4be" "atlas_selfbind_src_bin_atlas_general_gate_valid" 6 10 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_tests_atlas_behavioral_binding : Binding where
  segment := "tests_atlas_behavioral_binding"
  source := "crates/mizan-atlas-tools/tests/atlas_behavioral_binding.rs"
  sha256 := "0185f6ee18073bca18369cd48e049683f08f4e81f8198d7895b14c62a6ccb401"
  cardSha256 := "3de6af4dcd003456c441541d30f27c7a7e6af84db382f17b96f391ce63e40627"
  level := "empirical-only"
  theoremName := "atlas_selfbind_tests_atlas_behavioral_binding_valid"
  items := ["fn:strings_over", "fn:value_eq", "fn:parse_ok", "fn:canonical_opts", "const:FLOAT_TABLE", "fn:oracle_float", "fn:oracle_escape_ascii", "fn:oracle_canonical", "fn:oracle_escape_raw", "fn:oracle_dumps_opts", "fn:oracle_input", "fn:corpus_values", "fn:hash_kat", "fn:abb01_sha256_known_answer_and_shape", "fn:abb02_sha1_known_answer_and_shape", "fn:oracle_fnmatch_mode", "fn:class", "fn:rec", "fn:glob_corpus", "fn:glob_category", "const:SHARED_GLOB_VECTORS", "fn:abb03_04_05_globmatch_differential", "fn:abb06_json_parse_differential", "fn:abb07_json_roundtrip_canonical", "fn:oracle_indent", "fn:abb08_json_numbers", "fn:oracle_splitlines", "fn:oracle_splitlines_mode", "const:SHARED_SPLIT_VECTORS", "fn:abb09_py_splitlines", "fn:abb10_py_lower_char_len_prefix", "fn:oracle_repr", "fn:oracle_unrepr", "fn:abb11_py_repr_str", "fn:abb12_cross_registry_hash_json", "fn:abb_mutants_rejected_12_of_12"]
  explanationItems := ["fn:strings_over", "fn:value_eq", "fn:parse_ok", "fn:canonical_opts", "const:FLOAT_TABLE", "fn:oracle_float", "fn:oracle_escape_ascii", "fn:oracle_canonical", "fn:oracle_escape_raw", "fn:oracle_dumps_opts", "fn:oracle_input", "fn:corpus_values", "fn:hash_kat", "fn:abb01_sha256_known_answer_and_shape", "fn:abb02_sha1_known_answer_and_shape", "fn:oracle_fnmatch_mode", "fn:class", "fn:rec", "fn:glob_corpus", "fn:glob_category", "const:SHARED_GLOB_VECTORS", "fn:abb03_04_05_globmatch_differential", "fn:abb06_json_parse_differential", "fn:abb07_json_roundtrip_canonical", "fn:oracle_indent", "fn:abb08_json_numbers", "fn:oracle_splitlines", "fn:oracle_splitlines_mode", "const:SHARED_SPLIT_VECTORS", "fn:abb09_py_splitlines", "fn:abb10_py_lower_char_len_prefix", "fn:oracle_repr", "fn:oracle_unrepr", "fn:abb11_py_repr_str", "fn:abb12_cross_registry_hash_json", "fn:abb_mutants_rejected_12_of_12"]
  fnCount := 33
  itemCount := 36
  proofMapLean := ["AtlasBehavioralBinding.lean", "AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "11 differential tests, obligations ABB-01..ABB-12 on hash/globmatch/json/py vs NIST/Python known-answer vectors and naive spec models; deterministic enumeration, no RNG/saved files/skip-if-absent; Lean counterpart verified compiling 2026-12-28 (Lean 4.36.0 exit 0, 109 theorems, #print axioms no sorryAx) with shared glob vector table; rung10 expansion 2026-12-28: denominator item 26 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json)"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 0, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 18, .expect( = 0, panic!( = 7, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "Test file itself is empirical differential evidence, not proof; Lean JSON is canonical subset only (rejects floats/whitespace/\\u shipped accepts, accepts raw controls shipped rejects), Lean encode != Rust canonical dumps; declared subsets only (i64 integers etc.), NOT other 21 Atlas segments, NOT Rust=Lean for all inputs; assumes SHA collision resistance, NIST vectors, Python semantics as spec; binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11"
  contractSha256 := "464336692cfcb13b7db8f2077db466b5fd3507ee630aef1921840113ec75b6ae"
  obligationCount := 4

theorem atlas_selfbind_tests_atlas_behavioral_binding_valid :
    Valid binding_tests_atlas_behavioral_binding "0185f6ee18073bca18369cd48e049683f08f4e81f8198d7895b14c62a6ccb401" "atlas_selfbind_tests_atlas_behavioral_binding_valid" 33 36 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_tests_atlas_general_gate_cli : Binding where
  segment := "tests_atlas_general_gate_cli"
  source := "crates/mizan-atlas-tools/tests/atlas_general_gate_cli.rs"
  sha256 := "c3869632a6e837cf7cd73ea691fb4231971e7de5abd0f7e42f343bf95cbc6f5b"
  cardSha256 := "d2a8d7ef2cd8bcdecf68e69ab5561064917f26453ae8dd19ab63b09637a51394"
  level := "empirical-only"
  theoremName := "atlas_selfbind_tests_atlas_general_gate_cli_valid"
  items := ["static:COUNTER", "fn:fixture_dir", "fn:write_fixture", "fn:run_cli", "fn:stdout", "fn:honest_source", "fn:silent_source", "fn:honest_tree_scan_candidate_only_no_quality_credit", "fn:silent_tree_exits_nonzero_naming_the_finding", "fn:zero_test_tree_exits_nonzero", "fn:missing_root_exits_nonzero_with_usage_on_stderr", "fn:anchor_match_is_case_insensitive_and_wrong_anchor_fails", "fn:anchor_and_fingerprint_trim_surrounding_whitespace", "fn:never_compiled_only_tree_exits_nonzero_with_zero_tests", "fn:dead_external_mod_only_tree_exits_nonzero_and_live_mod_structural", "fn:block_doc_comment_doctest_only_tree_scan_only_loud_unproven", "fn:escape_in_filename_is_escaped_in_output", "fn:bad_arguments_exit_nonzero_with_usage_on_stderr", "fn:help_exits_zero", "fn:macro_pin_trivial_constant_declared_loud_credits_zero", "fn:exec_mutant_cap_below_locked_floor_rejected"]
  explanationItems := ["static:COUNTER", "fn:fixture_dir", "fn:write_fixture", "fn:run_cli", "fn:stdout", "fn:honest_source", "fn:silent_source", "fn:honest_tree_scan_candidate_only_no_quality_credit", "fn:silent_tree_exits_nonzero_naming_the_finding", "fn:zero_test_tree_exits_nonzero", "fn:missing_root_exits_nonzero_with_usage_on_stderr", "fn:anchor_match_is_case_insensitive_and_wrong_anchor_fails", "fn:anchor_and_fingerprint_trim_surrounding_whitespace", "fn:never_compiled_only_tree_exits_nonzero_with_zero_tests", "fn:dead_external_mod_only_tree_exits_nonzero_and_live_mod_structural", "fn:block_doc_comment_doctest_only_tree_scan_only_loud_unproven", "fn:escape_in_filename_is_escaped_in_output", "fn:bad_arguments_exit_nonzero_with_usage_on_stderr", "fn:help_exits_zero", "fn:macro_pin_trivial_constant_declared_loud_credits_zero", "fn:exec_mutant_cap_below_locked_floor_rejected"]
  fnCount := 20
  itemCount := 21
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "13 CLI tests: argument and exit-code behavior of atlas_general_gate binary on temp-dir fixture trees; rung10 expansion 2026-12-28: denominator item 27 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json)"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 20, std::process/process:: = 4, std::env/env:: = 2, Command:: = 1. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 0, .expect( = 26, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "Fixture-based empirical checks only; no Lean model of CLI logic (AtlasSelfBind model-level binding only); fixture sources assembled from fragments to stay clean under own scan; binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11"
  contractSha256 := "ddd557170d7a646402bb850a144de6480040df2f1473bf9d1f9abb9902df9540"
  obligationCount := 4

theorem atlas_selfbind_tests_atlas_general_gate_cli_valid :
    Valid binding_tests_atlas_general_gate_cli "c3869632a6e837cf7cd73ea691fb4231971e7de5abd0f7e42f343bf95cbc6f5b" "atlas_selfbind_tests_atlas_general_gate_cli_valid" 20 21 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_tests_atlas_general_gate_oracle : Binding where
  segment := "tests_atlas_general_gate_oracle"
  source := "crates/mizan-atlas-tools/tests/atlas_general_gate_oracle.rs"
  sha256 := "b2a8fee5f8d78d55ddd446dafe7f0314c1318e0f6e57ee1f10a9ed8ba76394d7"
  cardSha256 := "26c02eae55665e7e3dcf64879e26e76ceb4754328c86adebce319e02a4994c09"
  level := "empirical-only"
  theoremName := "atlas_selfbind_tests_atlas_general_gate_oracle_valid"
  items := ["static:COUNTER", "fn:fixture_dir", "fn:write_fixture", "fn:run_cli", "fn:run_cli_env", "fn:run_cli_cwd", "fn:stdout", "fn:assert_scan_structural_pass", "fn:scan_tree_source", "fn:q64_parenthesized_handle_is_print_only", "fn:q39_alias_scope_and_shadowing", "fn:q40_dead_cfg_alias_creates_no_alias", "fn:x22_bench_harness_false_is_declared_class", "fn:oracle_fixture", "fn:run_oracle", "fn:oracle_lists_macro_ignored_and_classifies_bench", "fn:oracle_snapshot_set_compare_names_missing_and_extra", "fn:oracle_failures_are_loud", "fn:scan_tree_files", "fn:repair_q64_handle_forms", "fn:repair_q39_macro_order_and_reexport", "fn:repair_empty_as_pass_forms", "fn:repair_autotests_autobenches_suppression", "fn:repair_oracle_duplicate_multiset_target_qualified", "fn:repair_oracle_cfg_scope_and_test_false", "fn:repair_oracle_timeout_group_kill_and_recursion_hardening", "fn:repair2_snapshot_read_before_cargo_buildrs", "fn:repair2_oracle_per_id_no_compensation", "fn:repair2_include_path_non_rs_scanned", "fn:repair2_process_exit_flagged", "fn:repair2_config_inline_autobins_doctest", "fn:repair2_alias_extern_self_crate_macro_arm_let_shadow", "fn:repair2_honest_example_bench_oracle", "fn:root5_crate", "fn:root5_oracle", "fn:root5_oracle_env_cwd", "fn:oracle_id_lines", "fn:root5_mutation_and_config_isolation", "fn:root5_target_containment_and_example_test_true", "fn:root5_dependency_macro_boundary", "fn:root5_honest_false_positives", "fn:root5_self_attack_extra", "fn:root6_declared_suppression_macro_credit_oracle", "fn:root6_seed_and_workspace_authority", "fn:root6_red_repair_shadow_doctest_workspace", "fn:root7_crate", "fn:root7_assert_contains", "fn:root7_ddoc_rustdoc_authority", "fn:ddoc01", "fn:ddoc02", "fn:ddoc05", "fn:ddoc06", "fn:ddoc11", "fn:ddoc13", "fn:ddoc16", "fn:ddoc22", "mod:tests", "fn:honest", "fn:ddoc03", "fn:ddoc04", "fn:ddoc07", "fn:ddoc08", "fn:ddoc12", "fn:ddoc15", "fn:ddoc19", "fn:ddoc20", "fn:ddoc21", "fn:ddoc23", "fn:ddoc24", "fn:dast36", "mod:tests", "fn:honest", "fn:ddoc09", "fn:ddoc10", "fn:ddoc14", "fn:ddoc17", "fn:ddoc18", "mod:tests", "fn:honest", "fn:root7_dast_ast_quality", "macro:fake_assert_def", "mod:fake", "macro:assert", "mod:dast01", "mod:dast02", "mod:dast03", "mod:dast04", "mod:dast05", "mod:dast06", "mod:dast07", "mod:dast08", "mod:dast09", "mod:dast10", "mod:dast11", "mod:dast12", "mod:dast13", "mod:dast14", "mod:dast15", "mod:dast16", "mod:dast17", "mod:dast18", "mod:dast19", "mod:dast20", "mod:dast21", "mod:dast22", "mod:dast23", "mod:dast24", "mod:dast25", "mod:dast26", "mod:dast27", "mod:dast28", "mod:dast29", "mod:dast30", "mod:dast31", "mod:dast32", "mod:dast33", "mod:dast34", "mod:dast35", "fn:root7_dhon_honest_controls", "fn:dhon16", "fn:dhon17", "mod:dhon01", "mod:dhon02", "mod:dhon03", "mod:dhon04", "mod:dhon05", "mod:dhon06", "mod:dhon07", "mod:dhon08", "mod:dhon09", "mod:dhon10", "mod:dhon11", "mod:dhon12", "mod:dhon13", "mod:dhon14", "mod:dhon15", "mod:dhon18", "mod:dhon19", "mod:dhon20", "mod:dhon21", "mod:dhon23", "mod:dhon24", "fn:root7_dmacro_rollback", "fn:root7_dsnap_multiset", "fn:root7_dopt_dependency_boundary", "fn:root7_dcfg_in_root_config", "fn:root7_self_attack_extras", "fn:root7_attempt2_constant_dead_shadow", "mod:a2_const_false", "mod:a2_iflet_none", "mod:a2_cmp_lt", "mod:a2_cmp_gt", "mod:a2_guard_false", "mod:a2_guard_const", "mod:a2_const_true", "mod:a2_local_const_true", "mod:a2_shadow_outer", "mod:a2_shadow_std", "fn:root7_attempt2_honest_twin", "mod:h_computed", "mod:h_let", "mod:h_std", "mod:h_branch", "mod:h_guard", "mod:h_const_branch", "fn:root7_attempt2_doctest_guard_and_fence_case", "fn:a2_doc_guard", "fn:a2_doc_honest", "fn:a2_doc_rust_case_print", "fn:a2_doc_rust_case_assert", "fn:root8_line_with", "fn:root8_assert_finding", "fn:root8_dplant8_scan", "fn:root8_dhon8_honest_and_cost", "mod:dhon8_01", "mod:dhon8_02", "mod:dhon8_03", "mod:dhon8_04", "mod:dhon8_05", "mod:dhon8_08", "mod:dhon8_09", "mod:dhon8_10", "mod:dhon8_11", "mod:dhon8_18", "mod:sibling19", "mod:dhon8_19", "mod:dhon8_20", "mod:dhon8_21", "mod:dhon8_22", "mod:dhon8_23", "mod:dhon8_24", "mod:dhon8_25", "mod:dhon8_26", "mod:dhon8_27", "mod:dhon8_28", "mod:dhon8_29", "mod:dhon8_32", "mod:dhon8_33", "mod:dhon8_36", "mod:dhon8_12", "mod:parent13", "mod:parent14", "mod:dhon8_15", "mod:dhon8_16", "mod:dhon8_17", "mod:dhon8_30", "mod:dhon8_34", "mod:dhon8_35", "mod:dhon8_06", "mod:dhon8_07", "fn:root8_ddoc8_doctests", "fn:ddoc8_01", "fn:ddoc8_02", "fn:ddoc8_05", "fn:ddoc8_06", "fn:ddoc8_11", "fn:ddoc8_13", "fn:ddoc8_16", "fn:ddoc8_22", "fn:ddoc8_28", "fn:ddoc8_28b", "fn:ddoc8_29", "fn:ddoc8_30", "fn:ddoc8_31", "fn:ddoc8_03", "fn:ddoc8_04", "fn:ddoc8_07", "fn:ddoc8_08", "fn:ddoc8_09", "fn:ddoc8_10", "fn:ddoc8_12", "fn:ddoc8_14", "fn:ddoc8_15", "fn:ddoc8_17", "fn:ddoc8_18", "fn:ddoc8_19", "fn:ddoc8_20", "fn:ddoc8_21", "fn:ddoc8_23", "fn:ddoc8_25", "fn:ddoc8_26", "fn:ddoc8_27", "fn:ddoc8_32", "fn:root8_dmacro8_rollback", "fn:root8_dsnap8_snapshot", "fn:root8_dopt8_boundary", "fn:root8_dcfg8_config", "fn:root8_dmir8_veto", "fn:kf", "mod:dmir8_01", "mod:dmir8_02", "const:F8", "mod:dmir8_03", "mod:dmir8_04", "mod:dmir8_05", "mod:dmir8_06", "mod:dmir8_07", "mod:dmir8_07twin", "mod:dmir8_08", "mod:dmir8_09", "mod:dmir8_10", "fn:k11", "mod:dmir8_11", "mod:dmir8_12", "fn:hash16", "mod:dmir8_13", "mod:dmir8_14", "mod:dmir8_15", "mod:dmir8_16", "mod:dmir8_17", "mod:dmir8_18", "mod:dmir8_19", "mod:dmir8_20", "mod:dmir8_21", "mod:dmir8_22", "mod:dmir8_23", "mod:dmir8_24", "mod:dmir8_25", "mod:dmir8_26", "mod:dmir8_27", "mod:dmir8_28", "mod:a29", "mod:b29", "mod:dmir8_29", "mod:dmir8_30", "mod:dmir8_31", "mod:dmir8_32", "struct:S33", "mod:dmir8_33", "mod:dmir8_34", "mod:begin_panic_twin", "mod:begin_panic_any_twin", "fn:root8_known_regression_shapes", "fn:root8_repair3_runtime_provenance", "mod:prov_call", "mod:prov_call_eq", "mod:prov_helper", "mod:prov_method", "mod:prov_method_chain", "mod:prov_question", "mod:prov_iterator", "mod:prov_iter_method", "mod:prov_field", "mod:prov_index", "mod:prov_enclosing", "mod:prov_if_let", "mod:prov_match", "mod:prov_let_else", "mod:prov_destructure", "mod:prov_matches", "mod:prov_ne", "mod:prov_mut_method", "fn:compute", "mod:prov_mir_veto", "mod:prov_mir_live", "fn:root8_attempt2_repair_classes", "fn:one_a2", "trait:TrA2", "struct:SA2", "fn:run_a2", "mod:a2_const_max", "mod:a2_const_min_import", "mod:a2_reflex_ge", "mod:a2_reflex_le", "mod:a2_plus0", "mod:a2_minus_self", "mod:a2_alias", "mod:a2_sq_guard", "mod:a2_mask_guard", "mod:a2_mod_guard", "mod:a2_or_guard", "mod:a2_push_len", "mod:a2_hashmap", "mod:a2_collect_lit", "mod:a2_once_for", "mod:a2_repeat_count", "mod:a2_for_array", "mod:a2_unwrap_ok", "mod:a2_fnptr", "mod:a2_renamed_const", "mod:a2_dyn_cond", "mod:a2_generic_cb", "mod:a2_generic_param", "mod:a2_forged_panic", "mod:a2_forged_fmt", "mod:a2_len_ge0", "mod:a2_env_count_ge0", "mod:a2h_matches", "mod:a2h_is_ok", "mod:a2h_bb_abs", "mod:a2h_float_abs", "mod:a2h_float_abs_let", "mod:a2h_max_rt", "mod:a2h_once_rt", "mod:a2h_unwrap_rt", "mod:a2h_push_rt", "mod:a2h_table", "mod:a2h_match_panic", "mod:a2h_custom_msg", "mod:a2h_parity_guard", "mod:a2h_mask_guard", "fn:one_a2", "fn:fetch_a2", "trait:TrA2", "struct:SA2", "fn:run_a2", "mod:a2o_forged", "mod:a2o_dyn", "mod:a2o_generic", "mod:a2o_matches", "mod:a2o_is_ok", "mod:a2o_bb_abs", "mod:a2o_float_abs", "mod:a2o_custom_msg", "fn:root9_crate", "fn:root9_exec_credit_honest_credited_planted_loud_exact_cost", "fn:add", "fn:boom", "mod:tests", "macro:gen_taut", "fn:root9_exec_credit_cli_honest_passes_tautology_loud", "fn:root9_attempt2_denominator_and_honest_fp_exact", "fn:code", "fn:helper", "fn:boom", "mod:tests", "fn:h", "fn:root10_compiler_denominator_nested_nonstmt_loud_honest_credited", "fn:add", "macro:verify", "mod:tests", "fn:root10_honest_passes_and_determinism_repeat_verdict_ids", "fn:root10_exit_tie_region_flip_and_dead_exit_not_credited", "fn:add", "mod:tests", "fn:root10_doctest_doc_attr_forms_loud_cost_blocking", "fn:f", "fn:g", "fn:add", "mod:tests", "fn:root10_attempt2_same_name_masking_loud", "fn:inner", "fn:add", "fn:other", "mod:a", "mod:b", "fn:gcheck", "fn:ccheck", "mod:tests", "fn:root10_attempt2_fn_pointer_and_cut_exit_abort_loud", "fn:add", "fn:cutexit", "fn:cutabort", "fn:afterret", "mod:tests", "fn:root10_attempt2_honest_unwrap_user_names_pass", "fn:add", "fn:maybe", "struct:Wrap", "fn:unwrap", "fn:expect", "mod:util", "mod:tests", "fn:root10_attempt2_doctest_rustdoc_item_loud", "fn:root10_completion_ffi_exit_and_cut_indirect_panic_loud", "fn:add", "fn:cut", "fn:boom", "fn:cut2", "mod:tests", "fn:root10_completion_user_result_wrapper_and_my_assert_failed_honest", "fn:add", "struct:ResultWrapper", "fn:my_assert_failed", "fn:honest", "mod:tests", "fn:root10_completion_union_counts_and_diff_credit_gate", "fn:add", "mod:tests", "fn:root10_completion2_inline_asm_loud", "fn:add", "fn:cut", "mod:tests", "fn:root10_completion2_no_mangle_user_exit_honest", "fn:add", "fn:cut", "mod:tests", "fn:root10_completion2_impl_method_once", "fn:add", "struct:S", "mod:tests", "fn:root10_completion2_union_region_loud", "fn:add", "fn:plain", "mod:tests", "fn:root10_completion3_union_accounting_honest_exact", "fn:root10_completion3_ambiguous_local_mod_std_honest_exact", "mod:a", "mod:b", "fn:add", "mod:tests", "fn:root10_completion3_candidate_cap_boundary_over_1024", "fn:root10_completion3_coverage_cap_hook_final_candidate_cap", "fn:root10_completion3_scope_from_rustc_invocation", "fn:root11_guard_flip_loud_h01_honest_credited_048_loud", "fn:f_q", "fn:guarded_exit", "fn:guarded_abort", "fn:guarded_panic", "fn:cchk", "fn:greet", "mod:tests", "fn:root11_attempt2_tautology_alias_loud_honest_credited", "fn:add", "fn:taut_eq", "fn:taut_or", "fn:table", "fn:guarded_bail", "fn:guarded_die", "fn:guarded_panic_any", "fn:rev", "fn:sum", "enum:E", "fn:val", "fn:gadd", "fn:sorted", "mod:tests"]
  explanationItems := ["static:COUNTER", "fn:fixture_dir", "fn:write_fixture", "fn:run_cli", "fn:run_cli_env", "fn:run_cli_cwd", "fn:stdout", "fn:assert_scan_structural_pass", "fn:scan_tree_source", "fn:q64_parenthesized_handle_is_print_only", "fn:q39_alias_scope_and_shadowing", "fn:q40_dead_cfg_alias_creates_no_alias", "fn:x22_bench_harness_false_is_declared_class", "fn:oracle_fixture", "fn:run_oracle", "fn:oracle_lists_macro_ignored_and_classifies_bench", "fn:oracle_snapshot_set_compare_names_missing_and_extra", "fn:oracle_failures_are_loud", "fn:scan_tree_files", "fn:repair_q64_handle_forms", "fn:repair_q39_macro_order_and_reexport", "fn:repair_empty_as_pass_forms", "fn:repair_autotests_autobenches_suppression", "fn:repair_oracle_duplicate_multiset_target_qualified", "fn:repair_oracle_cfg_scope_and_test_false", "fn:repair_oracle_timeout_group_kill_and_recursion_hardening", "fn:repair2_snapshot_read_before_cargo_buildrs", "fn:repair2_oracle_per_id_no_compensation", "fn:repair2_include_path_non_rs_scanned", "fn:repair2_process_exit_flagged", "fn:repair2_config_inline_autobins_doctest", "fn:repair2_alias_extern_self_crate_macro_arm_let_shadow", "fn:repair2_honest_example_bench_oracle", "fn:root5_crate", "fn:root5_oracle", "fn:root5_oracle_env_cwd", "fn:oracle_id_lines", "fn:root5_mutation_and_config_isolation", "fn:root5_target_containment_and_example_test_true", "fn:root5_dependency_macro_boundary", "fn:root5_honest_false_positives", "fn:root5_self_attack_extra", "fn:root6_declared_suppression_macro_credit_oracle", "fn:root6_seed_and_workspace_authority", "fn:root6_red_repair_shadow_doctest_workspace", "fn:root7_crate", "fn:root7_assert_contains", "fn:root7_ddoc_rustdoc_authority", "fn:ddoc01", "fn:ddoc02", "fn:ddoc05", "fn:ddoc06", "fn:ddoc11", "fn:ddoc13", "fn:ddoc16", "fn:ddoc22", "mod:tests", "fn:honest", "fn:ddoc03", "fn:ddoc04", "fn:ddoc07", "fn:ddoc08", "fn:ddoc12", "fn:ddoc15", "fn:ddoc19", "fn:ddoc20", "fn:ddoc21", "fn:ddoc23", "fn:ddoc24", "fn:dast36", "mod:tests", "fn:honest", "fn:ddoc09", "fn:ddoc10", "fn:ddoc14", "fn:ddoc17", "fn:ddoc18", "mod:tests", "fn:honest", "fn:root7_dast_ast_quality", "macro:fake_assert_def", "mod:fake", "macro:assert", "mod:dast01", "mod:dast02", "mod:dast03", "mod:dast04", "mod:dast05", "mod:dast06", "mod:dast07", "mod:dast08", "mod:dast09", "mod:dast10", "mod:dast11", "mod:dast12", "mod:dast13", "mod:dast14", "mod:dast15", "mod:dast16", "mod:dast17", "mod:dast18", "mod:dast19", "mod:dast20", "mod:dast21", "mod:dast22", "mod:dast23", "mod:dast24", "mod:dast25", "mod:dast26", "mod:dast27", "mod:dast28", "mod:dast29", "mod:dast30", "mod:dast31", "mod:dast32", "mod:dast33", "mod:dast34", "mod:dast35", "fn:root7_dhon_honest_controls", "fn:dhon16", "fn:dhon17", "mod:dhon01", "mod:dhon02", "mod:dhon03", "mod:dhon04", "mod:dhon05", "mod:dhon06", "mod:dhon07", "mod:dhon08", "mod:dhon09", "mod:dhon10", "mod:dhon11", "mod:dhon12", "mod:dhon13", "mod:dhon14", "mod:dhon15", "mod:dhon18", "mod:dhon19", "mod:dhon20", "mod:dhon21", "mod:dhon23", "mod:dhon24", "fn:root7_dmacro_rollback", "fn:root7_dsnap_multiset", "fn:root7_dopt_dependency_boundary", "fn:root7_dcfg_in_root_config", "fn:root7_self_attack_extras", "fn:root7_attempt2_constant_dead_shadow", "mod:a2_const_false", "mod:a2_iflet_none", "mod:a2_cmp_lt", "mod:a2_cmp_gt", "mod:a2_guard_false", "mod:a2_guard_const", "mod:a2_const_true", "mod:a2_local_const_true", "mod:a2_shadow_outer", "mod:a2_shadow_std", "fn:root7_attempt2_honest_twin", "mod:h_computed", "mod:h_let", "mod:h_std", "mod:h_branch", "mod:h_guard", "mod:h_const_branch", "fn:root7_attempt2_doctest_guard_and_fence_case", "fn:a2_doc_guard", "fn:a2_doc_honest", "fn:a2_doc_rust_case_print", "fn:a2_doc_rust_case_assert", "fn:root8_line_with", "fn:root8_assert_finding", "fn:root8_dplant8_scan", "fn:root8_dhon8_honest_and_cost", "mod:dhon8_01", "mod:dhon8_02", "mod:dhon8_03", "mod:dhon8_04", "mod:dhon8_05", "mod:dhon8_08", "mod:dhon8_09", "mod:dhon8_10", "mod:dhon8_11", "mod:dhon8_18", "mod:sibling19", "mod:dhon8_19", "mod:dhon8_20", "mod:dhon8_21", "mod:dhon8_22", "mod:dhon8_23", "mod:dhon8_24", "mod:dhon8_25", "mod:dhon8_26", "mod:dhon8_27", "mod:dhon8_28", "mod:dhon8_29", "mod:dhon8_32", "mod:dhon8_33", "mod:dhon8_36", "mod:dhon8_12", "mod:parent13", "mod:parent14", "mod:dhon8_15", "mod:dhon8_16", "mod:dhon8_17", "mod:dhon8_30", "mod:dhon8_34", "mod:dhon8_35", "mod:dhon8_06", "mod:dhon8_07", "fn:root8_ddoc8_doctests", "fn:ddoc8_01", "fn:ddoc8_02", "fn:ddoc8_05", "fn:ddoc8_06", "fn:ddoc8_11", "fn:ddoc8_13", "fn:ddoc8_16", "fn:ddoc8_22", "fn:ddoc8_28", "fn:ddoc8_28b", "fn:ddoc8_29", "fn:ddoc8_30", "fn:ddoc8_31", "fn:ddoc8_03", "fn:ddoc8_04", "fn:ddoc8_07", "fn:ddoc8_08", "fn:ddoc8_09", "fn:ddoc8_10", "fn:ddoc8_12", "fn:ddoc8_14", "fn:ddoc8_15", "fn:ddoc8_17", "fn:ddoc8_18", "fn:ddoc8_19", "fn:ddoc8_20", "fn:ddoc8_21", "fn:ddoc8_23", "fn:ddoc8_25", "fn:ddoc8_26", "fn:ddoc8_27", "fn:ddoc8_32", "fn:root8_dmacro8_rollback", "fn:root8_dsnap8_snapshot", "fn:root8_dopt8_boundary", "fn:root8_dcfg8_config", "fn:root8_dmir8_veto", "fn:kf", "mod:dmir8_01", "mod:dmir8_02", "const:F8", "mod:dmir8_03", "mod:dmir8_04", "mod:dmir8_05", "mod:dmir8_06", "mod:dmir8_07", "mod:dmir8_07twin", "mod:dmir8_08", "mod:dmir8_09", "mod:dmir8_10", "fn:k11", "mod:dmir8_11", "mod:dmir8_12", "fn:hash16", "mod:dmir8_13", "mod:dmir8_14", "mod:dmir8_15", "mod:dmir8_16", "mod:dmir8_17", "mod:dmir8_18", "mod:dmir8_19", "mod:dmir8_20", "mod:dmir8_21", "mod:dmir8_22", "mod:dmir8_23", "mod:dmir8_24", "mod:dmir8_25", "mod:dmir8_26", "mod:dmir8_27", "mod:dmir8_28", "mod:a29", "mod:b29", "mod:dmir8_29", "mod:dmir8_30", "mod:dmir8_31", "mod:dmir8_32", "struct:S33", "mod:dmir8_33", "mod:dmir8_34", "mod:begin_panic_twin", "mod:begin_panic_any_twin", "fn:root8_known_regression_shapes", "fn:root8_repair3_runtime_provenance", "mod:prov_call", "mod:prov_call_eq", "mod:prov_helper", "mod:prov_method", "mod:prov_method_chain", "mod:prov_question", "mod:prov_iterator", "mod:prov_iter_method", "mod:prov_field", "mod:prov_index", "mod:prov_enclosing", "mod:prov_if_let", "mod:prov_match", "mod:prov_let_else", "mod:prov_destructure", "mod:prov_matches", "mod:prov_ne", "mod:prov_mut_method", "fn:compute", "mod:prov_mir_veto", "mod:prov_mir_live", "fn:root8_attempt2_repair_classes", "fn:one_a2", "trait:TrA2", "struct:SA2", "fn:run_a2", "mod:a2_const_max", "mod:a2_const_min_import", "mod:a2_reflex_ge", "mod:a2_reflex_le", "mod:a2_plus0", "mod:a2_minus_self", "mod:a2_alias", "mod:a2_sq_guard", "mod:a2_mask_guard", "mod:a2_mod_guard", "mod:a2_or_guard", "mod:a2_push_len", "mod:a2_hashmap", "mod:a2_collect_lit", "mod:a2_once_for", "mod:a2_repeat_count", "mod:a2_for_array", "mod:a2_unwrap_ok", "mod:a2_fnptr", "mod:a2_renamed_const", "mod:a2_dyn_cond", "mod:a2_generic_cb", "mod:a2_generic_param", "mod:a2_forged_panic", "mod:a2_forged_fmt", "mod:a2_len_ge0", "mod:a2_env_count_ge0", "mod:a2h_matches", "mod:a2h_is_ok", "mod:a2h_bb_abs", "mod:a2h_float_abs", "mod:a2h_float_abs_let", "mod:a2h_max_rt", "mod:a2h_once_rt", "mod:a2h_unwrap_rt", "mod:a2h_push_rt", "mod:a2h_table", "mod:a2h_match_panic", "mod:a2h_custom_msg", "mod:a2h_parity_guard", "mod:a2h_mask_guard", "fn:one_a2", "fn:fetch_a2", "trait:TrA2", "struct:SA2", "fn:run_a2", "mod:a2o_forged", "mod:a2o_dyn", "mod:a2o_generic", "mod:a2o_matches", "mod:a2o_is_ok", "mod:a2o_bb_abs", "mod:a2o_float_abs", "mod:a2o_custom_msg", "fn:root9_crate", "fn:root9_exec_credit_honest_credited_planted_loud_exact_cost", "fn:add", "fn:boom", "mod:tests", "macro:gen_taut", "fn:root9_exec_credit_cli_honest_passes_tautology_loud", "fn:root9_attempt2_denominator_and_honest_fp_exact", "fn:code", "fn:helper", "fn:boom", "mod:tests", "fn:h", "fn:root10_compiler_denominator_nested_nonstmt_loud_honest_credited", "fn:add", "macro:verify", "mod:tests", "fn:root10_honest_passes_and_determinism_repeat_verdict_ids", "fn:root10_exit_tie_region_flip_and_dead_exit_not_credited", "fn:add", "mod:tests", "fn:root10_doctest_doc_attr_forms_loud_cost_blocking", "fn:f", "fn:g", "fn:add", "mod:tests", "fn:root10_attempt2_same_name_masking_loud", "fn:inner", "fn:add", "fn:other", "mod:a", "mod:b", "fn:gcheck", "fn:ccheck", "mod:tests", "fn:root10_attempt2_fn_pointer_and_cut_exit_abort_loud", "fn:add", "fn:cutexit", "fn:cutabort", "fn:afterret", "mod:tests", "fn:root10_attempt2_honest_unwrap_user_names_pass", "fn:add", "fn:maybe", "struct:Wrap", "fn:unwrap", "fn:expect", "mod:util", "mod:tests", "fn:root10_attempt2_doctest_rustdoc_item_loud", "fn:root10_completion_ffi_exit_and_cut_indirect_panic_loud", "fn:add", "fn:cut", "fn:boom", "fn:cut2", "mod:tests", "fn:root10_completion_user_result_wrapper_and_my_assert_failed_honest", "fn:add", "struct:ResultWrapper", "fn:my_assert_failed", "fn:honest", "mod:tests", "fn:root10_completion_union_counts_and_diff_credit_gate", "fn:add", "mod:tests", "fn:root10_completion2_inline_asm_loud", "fn:add", "fn:cut", "mod:tests", "fn:root10_completion2_no_mangle_user_exit_honest", "fn:add", "fn:cut", "mod:tests", "fn:root10_completion2_impl_method_once", "fn:add", "struct:S", "mod:tests", "fn:root10_completion2_union_region_loud", "fn:add", "fn:plain", "mod:tests", "fn:root10_completion3_union_accounting_honest_exact", "fn:root10_completion3_ambiguous_local_mod_std_honest_exact", "mod:a", "mod:b", "fn:add", "mod:tests", "fn:root10_completion3_candidate_cap_boundary_over_1024", "fn:root10_completion3_coverage_cap_hook_final_candidate_cap", "fn:root10_completion3_scope_from_rustc_invocation", "fn:root11_guard_flip_loud_h01_honest_credited_048_loud", "fn:f_q", "fn:guarded_exit", "fn:guarded_abort", "fn:guarded_panic", "fn:cchk", "fn:greet", "mod:tests", "fn:root11_attempt2_tautology_alias_loud_honest_credited", "fn:add", "fn:taut_eq", "fn:taut_or", "fn:table", "fn:guarded_bail", "fn:guarded_die", "fn:guarded_panic_any", "fn:rev", "fn:sum", "enum:E", "fn:val", "fn:gadd", "fn:sorted", "mod:tests"]
  fnCount := 229
  itemCount := 487
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "181 tests (root-4 lock): rustc/libtest denominator oracle through real CLI with real cargo-listed fixture crates, named prior-corpus cases Q64/Q39/Q40/X22 with honest controls and planted counterparts; rung10 expansion 2026-12-28: denominator item 28 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json)"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 198, std::process/process:: = 82, std::env/env:: = 28, Command:: = 7. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 57, .expect( = 151, panic!( = 27, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "Empirical oracle comparison within declared scope only (doctests outside oracle scope, declared dependency/workspace boundaries); no Lean model of scanner/oracle logic (AtlasSelfBind model-level binding only); binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11"
  contractSha256 := "39040ac0ee827be7d1db2385330760f5ef5cc17df375e399f1a13a072d613531"
  obligationCount := 8

theorem atlas_selfbind_tests_atlas_general_gate_oracle_valid :
    Valid binding_tests_atlas_general_gate_oracle "b2a8fee5f8d78d55ddd446dafe7f0314c1318e0f6e57ee1f10a9ed8ba76394d7" "atlas_selfbind_tests_atlas_general_gate_oracle_valid" 229 487 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_tests_atlas_obligations : Binding where
  segment := "tests_atlas_obligations"
  source := "crates/mizan-atlas-tools/tests/atlas_obligations.rs"
  sha256 := "1862f37718fa8388cc95149dbf4c296f749992a8be24de3174014c5d839fc4c8"
  cardSha256 := "5f5831324cab1b76b9d807f9a9a346a45900c9c5e2544f14caf57f243110076c"
  level := "empirical-only"
  theoremName := "atlas_selfbind_tests_atlas_obligations_valid"
  items := ["mod:atlas_items_segment", "static:SEQ", "fn:temp_root", "fn:write", "fn:run_bin", "fn:stdout", "fn:stderr", "fn:obl_argparse_py_int_underscores_and_sign", "fn:obl_argparse_abbrev_flag_int_str", "fn:clamp_record", "fn:obl_contract_clamp_verify_exact_counts", "fn:obl_contract_tampered_ensures_rejected_after_rebind", "fn:obl_atlas_gate_sorry_atoms_ignores_comments_and_strings", "fn:obl_atlas_gate_textual_defaults_namespaced", "fn:obl_atlas_graph_nid_known_vector_and_refusal", "fn:obl_atlas_graph_validate_rejects_dangling_and_unknown_dimension", "fn:impact_fixture", "fn:obl_atlas_impact_reverse_reachability_depths", "fn:obl_atlas_impact_unknown_dimension_and_query_refused", "fn:obl_atlas_items_strip_rust_blanks_strings_and_comments", "fn:obl_atlas_items_match_anchored_and_rejects_non_decl", "fn:obl_atlas_modes_bray_curtis_exact_values", "fn:obl_atlas_modes_sccs_cycles_and_self_loop", "fn:obl_atlas_premise_unknown_registry_key_is_error", "fn:obl_atlas_premise_duplicate_leaf_id_is_error", "fn:repair_evidence", "fn:obl_atlas_repair_derive_exact_calibration", "fn:obl_atlas_repair_intersect_fail_closed_and_dup_key", "fn:obl_atlas_toml_dotted_table_nests", "fn:obl_atlas_toml_array_tables_and_duplicate_key_refused", "fn:obl_atlas_write_compact_dumps_and_py_repr", "fn:obl_atlas_write_svg_escapes_and_unknown_mode_refused", "fn:remote_fixture", "fn:remote_manifest", "fn:remote_run", "fn:obl_remote_diff_verified_match_exit_zero", "fn:obl_remote_diff_differing_exit_three_counts", "fn:code_atlas_fixture", "fn:obl_code_atlas_definitions_finds_exact_item", "fn:obl_code_atlas_search_case_insensitive_lines", "fn:obl_gen_code_map_writes_module_tree_for_fixture", "fn:obl_gen_code_map_missing_manifest_fails_closed", "fn:obl_globmatch_fnmatch_classes_and_negation", "fn:obl_globmatch_glob_files_recursive_exact_keys", "fn:obl_hash_sha256_known_vectors", "fn:obl_hash_sha1_and_git_blob_known_vectors", "fn:obl_json_parse_and_sorted_dumps_exact", "fn:obl_json_extra_data_refused_and_py_float_exponent", "fn:obl_lib_surface_atlas_toml_is_nested_parser", "fn:obl_lib_surface_every_module_callable", "fn:obl_py_repr_and_splitlines_python_semantics", "fn:obl_py_civil_from_unix_and_isoformat_validation", "fn:obl_toml_parse_values_and_table", "fn:obl_toml_dotted_keys_nest_and_duplicate_refused", "fn:obl_cli_impact_depth_option_reaches_mode", "fn:obl_cli_similar_top_option_limits_rows", "fn:repair_record", "fn:obl_repair_test_honest_record_passes", "fn:obl_repair_test_fabricated_trust_rejected", "fn:obl_remote_test_local_only_and_remote_only_classified", "fn:obl_remote_test_unverified_manifest_never_matches", "fn:obl10_rung2_argparse_prefix_and_int", "fn:obl10_rung2_hash_sha1_vectors", "fn:obl10_rung2_glob_star_question", "fn:obl10_rung2_json_escape_roundtrip", "fn:obl10_rung2_py_repr_lower", "fn:obl10_rung2_modes_round_half_even", "fn:obl10_rung2_repair_segment_id_bounds", "fn:obl10_rung2_general_gate_count_surface", "fn:fragment_case", "fn:obl_fragment12_invariant_loud_no_credit", "fn:obl_fragment12_forwarded_closure_loud", "fn:obl_fragment12_identity_loud", "fn:obl_fragment12_multiply_credited_with_witness", "fn:obl_fragment12_live_unwrap_is_behaviour", "fn:obl_fragment12_dead_hazard_loud", "fn:obl_fragment12_clamp_boundary_credited", "fn:obl_fragment12_scope_and_caps_declared", "fn:obl_depth16_patterns_mode_concrete", "fn:obl_depth16_passed_except_denominator_concrete", "fn:obl_depth16_audit_baseline_concrete", "fn:obl_depth16_patterns_empty_no_systematic", "fn:obl_oracle_duplicate_ids_loud_named", "fn:obl_oracle_gate_config_defaults_concrete", "fn:obl_oracle_scan_empty_tree_never_passes", "fn:obl_oracle_config_normalizes_extensions"]
  explanationItems := ["mod:atlas_items_segment", "static:SEQ", "fn:temp_root", "fn:write", "fn:run_bin", "fn:stdout", "fn:stderr", "fn:obl_argparse_py_int_underscores_and_sign", "fn:obl_argparse_abbrev_flag_int_str", "fn:clamp_record", "fn:obl_contract_clamp_verify_exact_counts", "fn:obl_contract_tampered_ensures_rejected_after_rebind", "fn:obl_atlas_gate_sorry_atoms_ignores_comments_and_strings", "fn:obl_atlas_gate_textual_defaults_namespaced", "fn:obl_atlas_graph_nid_known_vector_and_refusal", "fn:obl_atlas_graph_validate_rejects_dangling_and_unknown_dimension", "fn:impact_fixture", "fn:obl_atlas_impact_reverse_reachability_depths", "fn:obl_atlas_impact_unknown_dimension_and_query_refused", "fn:obl_atlas_items_strip_rust_blanks_strings_and_comments", "fn:obl_atlas_items_match_anchored_and_rejects_non_decl", "fn:obl_atlas_modes_bray_curtis_exact_values", "fn:obl_atlas_modes_sccs_cycles_and_self_loop", "fn:obl_atlas_premise_unknown_registry_key_is_error", "fn:obl_atlas_premise_duplicate_leaf_id_is_error", "fn:repair_evidence", "fn:obl_atlas_repair_derive_exact_calibration", "fn:obl_atlas_repair_intersect_fail_closed_and_dup_key", "fn:obl_atlas_toml_dotted_table_nests", "fn:obl_atlas_toml_array_tables_and_duplicate_key_refused", "fn:obl_atlas_write_compact_dumps_and_py_repr", "fn:obl_atlas_write_svg_escapes_and_unknown_mode_refused", "fn:remote_fixture", "fn:remote_manifest", "fn:remote_run", "fn:obl_remote_diff_verified_match_exit_zero", "fn:obl_remote_diff_differing_exit_three_counts", "fn:code_atlas_fixture", "fn:obl_code_atlas_definitions_finds_exact_item", "fn:obl_code_atlas_search_case_insensitive_lines", "fn:obl_gen_code_map_writes_module_tree_for_fixture", "fn:obl_gen_code_map_missing_manifest_fails_closed", "fn:obl_globmatch_fnmatch_classes_and_negation", "fn:obl_globmatch_glob_files_recursive_exact_keys", "fn:obl_hash_sha256_known_vectors", "fn:obl_hash_sha1_and_git_blob_known_vectors", "fn:obl_json_parse_and_sorted_dumps_exact", "fn:obl_json_extra_data_refused_and_py_float_exponent", "fn:obl_lib_surface_atlas_toml_is_nested_parser", "fn:obl_lib_surface_every_module_callable", "fn:obl_py_repr_and_splitlines_python_semantics", "fn:obl_py_civil_from_unix_and_isoformat_validation", "fn:obl_toml_parse_values_and_table", "fn:obl_toml_dotted_keys_nest_and_duplicate_refused", "fn:obl_cli_impact_depth_option_reaches_mode", "fn:obl_cli_similar_top_option_limits_rows", "fn:repair_record", "fn:obl_repair_test_honest_record_passes", "fn:obl_repair_test_fabricated_trust_rejected", "fn:obl_remote_test_local_only_and_remote_only_classified", "fn:obl_remote_test_unverified_manifest_never_matches", "fn:obl10_rung2_argparse_prefix_and_int", "fn:obl10_rung2_hash_sha1_vectors", "fn:obl10_rung2_glob_star_question", "fn:obl10_rung2_json_escape_roundtrip", "fn:obl10_rung2_py_repr_lower", "fn:obl10_rung2_modes_round_half_even", "fn:obl10_rung2_repair_segment_id_bounds", "fn:obl10_rung2_general_gate_count_surface", "fn:fragment_case", "fn:obl_fragment12_invariant_loud_no_credit", "fn:obl_fragment12_forwarded_closure_loud", "fn:obl_fragment12_identity_loud", "fn:obl_fragment12_multiply_credited_with_witness", "fn:obl_fragment12_live_unwrap_is_behaviour", "fn:obl_fragment12_dead_hazard_loud", "fn:obl_fragment12_clamp_boundary_credited", "fn:obl_fragment12_scope_and_caps_declared", "fn:obl_depth16_patterns_mode_concrete", "fn:obl_depth16_passed_except_denominator_concrete", "fn:obl_depth16_audit_baseline_concrete", "fn:obl_depth16_patterns_empty_no_systematic", "fn:obl_oracle_duplicate_ids_loud_named", "fn:obl_oracle_gate_config_defaults_concrete", "fn:obl_oracle_scan_empty_tree_never_passes", "fn:obl_oracle_config_normalizes_extensions"]
  fnCount := 84
  itemCount := 86
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "46 rung-1 behavioral obligation tests for Atlas denominator segments 1-23 plus 8 rung10 tests for segment 31, registered in crates/mizan-gates-a/atlas-obligations.json with named planted fault each; concrete expected values; rung10 expansion 2026-12-28: denominator item 29 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json)"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 22, std::process/process:: = 4, std::env/env:: = 10, Command:: = 3. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 38, .expect( = 10, panic!( = 9, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "Sampled checks, explicitly not completeness over extracted-fn denominator; AtlasSelfBind binds obligation counts/presence at model level only and refutes Valid=>obligations pass; no Lean match for test logic; binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11"
  contractSha256 := "6bc04ccd9c9e3f84a15676e8a16a4ee92755b37aa71898b2b86dbbd29ef41d10"
  obligationCount := 8

theorem atlas_selfbind_tests_atlas_obligations_valid :
    Valid binding_tests_atlas_obligations "1862f37718fa8388cc95149dbf4c296f749992a8be24de3174014c5d839fc4c8" "atlas_selfbind_tests_atlas_obligations_valid" 84 86 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_tests_atlas_obligations_lib : Binding where
  segment := "tests_atlas_obligations_lib"
  source := "crates/mizan-atlas-tools/tests/atlas_obligations_lib.rs"
  sha256 := "43acb68b9d84464727fe3eb01afe3060dce302eeec2e82706a9e8bce20268fa0"
  cardSha256 := "105ca9ca8b0acbc11d87e7b77ade89e5c067c5d563cab67382561df577c9eed9"
  level := "empirical-only"
  theoremName := "atlas_selfbind_tests_atlas_obligations_lib_valid"
  items := ["fn:pj", "fn:obl2_lib_surface_graph_modes_write_callable", "fn:obl2_lib_surface_premise_impact_items_callable", "fn:obl2_lib_surface_atlas_items_public", "fn:obl10_lib_text", "fn:obl10_lib_surface_general_gate_public", "fn:obl10_lib_surface_contract_gate_public", "fn:obl10_lib_surface_toml_parsers_public", "fn:obl10_lib_surface_foundation_public"]
  explanationItems := ["fn:pj", "fn:obl2_lib_surface_graph_modes_write_callable", "fn:obl2_lib_surface_premise_impact_items_callable", "fn:obl2_lib_surface_atlas_items_public", "fn:obl10_lib_text", "fn:obl10_lib_surface_general_gate_public", "fn:obl10_lib_surface_contract_gate_public", "fn:obl10_lib_surface_toml_parsers_public", "fn:obl10_lib_surface_foundation_public"]
  fnCount := 9
  itemCount := 9
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "3 rung-2 obligation tests for src_lib public surface segment plus 4 rung10 lib-surface tests, isolated so dropping a module fails at runtime not compile of whole rung-2 file; rung10 expansion 2026-12-28: denominator item 30 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json)"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 8, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 4, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "Sampled surface checks only; AtlasSelfBind model-level binding only, no Lean match for test logic; binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11"
  contractSha256 := "1afee3fb6358f94e937baff1654ac0447bcfc23a194ccf3d73dc84e4389dbc03"
  obligationCount := 4

theorem atlas_selfbind_tests_atlas_obligations_lib_valid :
    Valid binding_tests_atlas_obligations_lib "43acb68b9d84464727fe3eb01afe3060dce302eeec2e82706a9e8bce20268fa0" "atlas_selfbind_tests_atlas_obligations_lib_valid" 9 9 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_tests_atlas_obligations_rung2 : Binding where
  segment := "tests_atlas_obligations_rung2"
  source := "crates/mizan-atlas-tools/tests/atlas_obligations_rung2.rs"
  sha256 := "87456ca7e62d5274d3f9eccb4d23558939134f05b5e2581edd1421e24ba9cbfc"
  cardSha256 := "eff08d43ac6aefea51a27ef5c9494f23c04b6a9c1e9848fa2a36b56f0ca43867"
  level := "empirical-only"
  theoremName := "atlas_selfbind_tests_atlas_obligations_rung2_valid"
  items := ["mod:atlas_items_segment", "static:SEQ", "fn:temp_root", "fn:write", "fn:run_bin", "fn:stdout", "fn:stderr", "fn:pj", "fn:argv", "fn:obl2_argparse_exact_match_wins_over_prefix", "fn:obl2_argparse_missing_option_defaults", "fn:clamp_record2", "fn:obl2_contract_binding_changes_with_code", "fn:obl2_contract_required_facts_exact_entries", "fn:obl2_contract_encode_header_and_instr_cap", "fn:obl2_contract_obligations_on_change_directional", "fn:obl2_contract_canonical_text_exact", "fn:obl2_contract_tampered_binding_rejected", "fn:obl2_contract_version_refused", "fn:obl2_contract_rebind_restores_after_fact_tamper", "fn:honest_gate_evidence", "fn:obl2_atlas_gate_evaluate_accepts_honest_refuses_sorry", "fn:obl2_atlas_gate_registry_verify_and_root", "fn:obl2_graph_load_config_dict_values", "fn:obl2_graph_load_config_unknown_key_refused", "fn:obl2_graph_load_config_wrong_type_refused", "fn:obl2_graph_audit_baseline_document_exact", "fn:obl2_graph_load_audit_baseline_roundtrip_and_bad", "fn:obl2_graph_validate_duplicate_node_and_stats", "fn:obl2_graph_build_missing_root_refused", "fn:obl2_graph_nid_kind_separates_identity", "fn:impact_fixture2", "fn:obl2_impact_index_prefix_query", "fn:obl2_impact_negative_depth_and_empty_query_refused", "fn:obl2_items_strip_lean_blanks_comments_and_strings", "fn:obl2_items_match_lean_and_macro", "fn:obl2_modes_py_round_bankers", "fn:obl2_modes_pattern_vector_dimension_order", "fn:obl2_modes_directed_pattern_vector_in_out", "fn:obl2_modes_relative_score_exact_and_refusals", "fn:obl2_modes_strip_rust_and_lean", "fn:obl2_modes_gap_signals_counts", "fn:obl2_modes_similar_top_refused", "fn:obl2_modes_impact_subset_refusals", "fn:obl2_premise_wrong_schema_is_error", "fn:obl2_premise_proven_without_theorem_link_is_error", "fn:obl2_repair_validators", "fn:obl2_repair_semantic_id_and_render", "fn:obl2_atlas_toml_inline_table_and_array", "fn:obl2_atlas_toml_string_escapes_and_literal", "fn:obl2_write_py_str_vs_py_repr", "fn:obl2_write_summary_strips_config_path_and_caps", "fn:obl2_write_bare_report_counts_and_search", "fn:obl2_write_outputs_writes_atlas_json_without_lines", "fn:obl2_write_compact_escapes", "fn:obl2_write_svg_3d_mode_accepted", "fn:obl2_write_fuzz_plan_limit_refused", "fn:obl2_write_outputs_non_object_refused", "fn:obl2_remote_diff_help_exit_zero", "fn:obl2_remote_diff_unknown_arg_exit_two", "fn:code_atlas_fixture2", "fn:obl2_code_atlas_definitions_missing_is_empty_success", "fn:obl2_code_atlas_help_and_unknown_arg", "fn:gen_code_map_run", "fn:gen_fixture2", "fn:obl2_gen_code_map_module_tree_lists_both_crates", "fn:obl2_gen_code_map_depgraph_has_dependency_edge", "fn:obl2_globmatch_unterminated_class_is_literal", "fn:obl2_globmatch_glob_files_nonrecursive_and_magic", "fn:obl2_hash_sha256_multiblock_vector", "fn:obl2_hash_sha1_empty_and_git_blob_empty", "fn:obl2_json_depth_cap_is_typed_error", "fn:obl2_json_value_semantics_and_ascii_dumps", "fn:obl2_py_char_prefix_len_unicode", "fn:obl2_py_normalize_relpath_expanduser", "fn:obl2_toml_inline_table_and_array", "fn:obl2_toml_string_escapes_and_literal", "fn:obl2_cli_bare_no_write_prints_without_writing", "fn:obl2_cli_fuzz_limit_zero_rejected", "fn:repair_record2", "fn:obl2_repair_test_registry_duplicate_rejected", "fn:obl2_repair_test_freshness_only_after_verify", "fn:remote_fixture2", "fn:obl2_remote_test_structural_defect_manifest_refused", "fn:obl2_remote_test_missing_manifest_file_refused", "fn:obl2_atlas_gate_each_allowed_axiom_accepted", "fn:obl2_graph_stem_str_module_resolution", "fn:obl2_items_match_inline_and_anchored_multi_decl", "fn:obl2_modes_gap_signals_negative_cap_slice", "fn:obl2_atlas_toml_radix_integer_literals", "fn:obl2_write_svg_quote_and_ampersand_escaped", "fn:obl2_gen_code_map_module_lines_in_json", "fn:obl2_repair_test_unchecked_decisive_grade_refused", "fn:obl2_remote_test_consistent_blob_and_sha_accepted", "fn:obl2r_argparse_ambiguous_exactly_two_options", "fn:obl2r_atlas_gate_duplicate_const_refused", "fn:obl2r_graph_py_round_half_even_tie_in_signal", "fn:obl2r_impact_index_duplicate_node_id_refused", "fn:obl2r_impact_exact_first_suffix_match", "fn:obl2r_items_lean_abbrev_extracted", "fn:obl2r_items_rust_union_extracted", "fn:obl2r_modes_systematic_patterns_share_boundary", "fn:obl2r_modes_bray_curtis_zero_vectors", "fn:obl2r_premise_tested_without_test_link_is_error", "fn:obl2r_premise_empirical_with_theorem_link_is_error", "fn:obl2r_repair_derive_saturation_penalty", "fn:obl2r_repair_reserved_id_case_insensitive", "fn:obl2r_atlas_toml_negative_infinity", "fn:obl2r_write_py_repr_duplicate_key_last_wins", "fn:obl2r_write_svg_single_quote_escaped", "fn:remote_manifest2", "fn:obl2r_remote_diff_empty_file_bytes_zero_accepted", "fn:obl2r_remote_diff_head_not_rechecked_downgrades", "fn:obl2r_code_atlas_search_covers_lean_files", "fn:obl2r_code_atlas_impact_rows_not_truncated_to_one", "fn:obl2r_gen_code_map_module_lines_stdout", "fn:obl2r_gen_code_map_depgraph_rankdir_bt", "fn:obl2r_globmatch_class_range_upper_inclusive", "fn:obl2r_globmatch_glob_does_not_descend_symlink", "fn:obl2r_json_surrogate_pair_decodes", "fn:obl2r_json_truthy_negative_float", "fn:obl2r_py_isoformat_leap_century", "fn:obl2r_py_splitlines_nel", "fn:obl2r_toml_hex_integer_literal", "fn:obl2r_toml_basic_string_tab_escape", "fn:obl2r_cli_patterns_prints_systematic_patterns", "fn:obl2r_cli_suggestions_prints_suggestions", "fn:obl2r_repair_test_killed_exceeds_total_refused", "fn:obl2r_repair_test_same_fingerprint_two_segments_refused", "fn:obl2r_remote_test_one_defect_never_claims_readback", "fn:obl10_honest_src", "fn:obl10_empty_src", "fn:obl10_general_bin", "fn:obl10_general_scan_empty_and_print_kinds", "fn:obl10_general_scan_ignore_reason_gate", "fn:obl10_general_count_tests_languages", "fn:obl10_general_config_validate_and_fingerprint", "fn:obl10_general_manifest_anchor_and_canonical", "fn:obl10_general_scan_tree_honest_and_silent", "fn:obl10_general_verify_tree_drift", "fn:obl10_general_scan_rust_source_counts", "fn:obl10_general_bin_help_and_bad_arg", "fn:obl10_general_bin_honest_tree_counts", "fn:obl10_general_bin_silent_tree_fails_named", "fn:obl10_general_bin_missing_root_usage", "fn:obl10_behavioral_hash_known_answers", "fn:obl10_behavioral_globmatch_classes", "fn:obl10_behavioral_json_canonical", "fn:obl10_behavioral_py_helpers", "fn:obl10_cli_zero_test_tree_fails", "fn:obl10_cli_anchor_case_insensitive", "fn:obl10_cli_fingerprint_mismatch_fails", "fn:obl10_cli_macro_pin_exact_required", "fn:obl10_oracle_compare_snapshot_multiset", "fn:obl10_oracle_snapshot_read_trims_and_hashes", "fn:obl10_oracle_scan_source_python_js_go_kinds", "fn:obl10_oracle_count_tests_bom_and_other", "fn:obl10_obligations_argparse_int", "fn:obl10_obligations_gate_sorry_atoms", "fn:obl10_obligations_graph_nid", "fn:obl10_obligations_modes_py_round", "fn:obl10_obligations_repair_valid_segment_id", "fn:obl10_obligations_toml_parse", "fn:obl10_obligations_json_numbers", "fn:obl10_obligations_hash_glob_surface", "fn:obl10_partition_hash_length_residues", "fn:obl10_partition_glob_exhaustive_small", "fn:obl10_partition_json_depth_and_i64", "fn:obl10_partition_py_float_splitlines", "fn:obl10_scoped_json_i64_boundary_refusal", "fn:obl10_scoped_json_depth_cap", "fn:obl10_scoped_py_lower_repr_subset", "fn:obl10_scoped_glob_class_negation", "fn:obl11_json_obj_s_float_repr_cmp", "fn:obl11_py_os_error_and_now_stamps", "fn:obl11_modes_audit_baseline_roundtrip", "fn:obl11_modes_fuzz_harness_discovery_and_wrappers", "fn:obl11_repair_ledger_and_registry_segment_credit", "fn:obl11_gate_registry_report_clean_anchored", "fn:obl11_write_fingerprint_cache_scip_cargo", "fn:obl11_contract_build_record_unbound_links"]
  explanationItems := ["mod:atlas_items_segment", "static:SEQ", "fn:temp_root", "fn:write", "fn:run_bin", "fn:stdout", "fn:stderr", "fn:pj", "fn:argv", "fn:obl2_argparse_exact_match_wins_over_prefix", "fn:obl2_argparse_missing_option_defaults", "fn:clamp_record2", "fn:obl2_contract_binding_changes_with_code", "fn:obl2_contract_required_facts_exact_entries", "fn:obl2_contract_encode_header_and_instr_cap", "fn:obl2_contract_obligations_on_change_directional", "fn:obl2_contract_canonical_text_exact", "fn:obl2_contract_tampered_binding_rejected", "fn:obl2_contract_version_refused", "fn:obl2_contract_rebind_restores_after_fact_tamper", "fn:honest_gate_evidence", "fn:obl2_atlas_gate_evaluate_accepts_honest_refuses_sorry", "fn:obl2_atlas_gate_registry_verify_and_root", "fn:obl2_graph_load_config_dict_values", "fn:obl2_graph_load_config_unknown_key_refused", "fn:obl2_graph_load_config_wrong_type_refused", "fn:obl2_graph_audit_baseline_document_exact", "fn:obl2_graph_load_audit_baseline_roundtrip_and_bad", "fn:obl2_graph_validate_duplicate_node_and_stats", "fn:obl2_graph_build_missing_root_refused", "fn:obl2_graph_nid_kind_separates_identity", "fn:impact_fixture2", "fn:obl2_impact_index_prefix_query", "fn:obl2_impact_negative_depth_and_empty_query_refused", "fn:obl2_items_strip_lean_blanks_comments_and_strings", "fn:obl2_items_match_lean_and_macro", "fn:obl2_modes_py_round_bankers", "fn:obl2_modes_pattern_vector_dimension_order", "fn:obl2_modes_directed_pattern_vector_in_out", "fn:obl2_modes_relative_score_exact_and_refusals", "fn:obl2_modes_strip_rust_and_lean", "fn:obl2_modes_gap_signals_counts", "fn:obl2_modes_similar_top_refused", "fn:obl2_modes_impact_subset_refusals", "fn:obl2_premise_wrong_schema_is_error", "fn:obl2_premise_proven_without_theorem_link_is_error", "fn:obl2_repair_validators", "fn:obl2_repair_semantic_id_and_render", "fn:obl2_atlas_toml_inline_table_and_array", "fn:obl2_atlas_toml_string_escapes_and_literal", "fn:obl2_write_py_str_vs_py_repr", "fn:obl2_write_summary_strips_config_path_and_caps", "fn:obl2_write_bare_report_counts_and_search", "fn:obl2_write_outputs_writes_atlas_json_without_lines", "fn:obl2_write_compact_escapes", "fn:obl2_write_svg_3d_mode_accepted", "fn:obl2_write_fuzz_plan_limit_refused", "fn:obl2_write_outputs_non_object_refused", "fn:obl2_remote_diff_help_exit_zero", "fn:obl2_remote_diff_unknown_arg_exit_two", "fn:code_atlas_fixture2", "fn:obl2_code_atlas_definitions_missing_is_empty_success", "fn:obl2_code_atlas_help_and_unknown_arg", "fn:gen_code_map_run", "fn:gen_fixture2", "fn:obl2_gen_code_map_module_tree_lists_both_crates", "fn:obl2_gen_code_map_depgraph_has_dependency_edge", "fn:obl2_globmatch_unterminated_class_is_literal", "fn:obl2_globmatch_glob_files_nonrecursive_and_magic", "fn:obl2_hash_sha256_multiblock_vector", "fn:obl2_hash_sha1_empty_and_git_blob_empty", "fn:obl2_json_depth_cap_is_typed_error", "fn:obl2_json_value_semantics_and_ascii_dumps", "fn:obl2_py_char_prefix_len_unicode", "fn:obl2_py_normalize_relpath_expanduser", "fn:obl2_toml_inline_table_and_array", "fn:obl2_toml_string_escapes_and_literal", "fn:obl2_cli_bare_no_write_prints_without_writing", "fn:obl2_cli_fuzz_limit_zero_rejected", "fn:repair_record2", "fn:obl2_repair_test_registry_duplicate_rejected", "fn:obl2_repair_test_freshness_only_after_verify", "fn:remote_fixture2", "fn:obl2_remote_test_structural_defect_manifest_refused", "fn:obl2_remote_test_missing_manifest_file_refused", "fn:obl2_atlas_gate_each_allowed_axiom_accepted", "fn:obl2_graph_stem_str_module_resolution", "fn:obl2_items_match_inline_and_anchored_multi_decl", "fn:obl2_modes_gap_signals_negative_cap_slice", "fn:obl2_atlas_toml_radix_integer_literals", "fn:obl2_write_svg_quote_and_ampersand_escaped", "fn:obl2_gen_code_map_module_lines_in_json", "fn:obl2_repair_test_unchecked_decisive_grade_refused", "fn:obl2_remote_test_consistent_blob_and_sha_accepted", "fn:obl2r_argparse_ambiguous_exactly_two_options", "fn:obl2r_atlas_gate_duplicate_const_refused", "fn:obl2r_graph_py_round_half_even_tie_in_signal", "fn:obl2r_impact_index_duplicate_node_id_refused", "fn:obl2r_impact_exact_first_suffix_match", "fn:obl2r_items_lean_abbrev_extracted", "fn:obl2r_items_rust_union_extracted", "fn:obl2r_modes_systematic_patterns_share_boundary", "fn:obl2r_modes_bray_curtis_zero_vectors", "fn:obl2r_premise_tested_without_test_link_is_error", "fn:obl2r_premise_empirical_with_theorem_link_is_error", "fn:obl2r_repair_derive_saturation_penalty", "fn:obl2r_repair_reserved_id_case_insensitive", "fn:obl2r_atlas_toml_negative_infinity", "fn:obl2r_write_py_repr_duplicate_key_last_wins", "fn:obl2r_write_svg_single_quote_escaped", "fn:remote_manifest2", "fn:obl2r_remote_diff_empty_file_bytes_zero_accepted", "fn:obl2r_remote_diff_head_not_rechecked_downgrades", "fn:obl2r_code_atlas_search_covers_lean_files", "fn:obl2r_code_atlas_impact_rows_not_truncated_to_one", "fn:obl2r_gen_code_map_module_lines_stdout", "fn:obl2r_gen_code_map_depgraph_rankdir_bt", "fn:obl2r_globmatch_class_range_upper_inclusive", "fn:obl2r_globmatch_glob_does_not_descend_symlink", "fn:obl2r_json_surrogate_pair_decodes", "fn:obl2r_json_truthy_negative_float", "fn:obl2r_py_isoformat_leap_century", "fn:obl2r_py_splitlines_nel", "fn:obl2r_toml_hex_integer_literal", "fn:obl2r_toml_basic_string_tab_escape", "fn:obl2r_cli_patterns_prints_systematic_patterns", "fn:obl2r_cli_suggestions_prints_suggestions", "fn:obl2r_repair_test_killed_exceeds_total_refused", "fn:obl2r_repair_test_same_fingerprint_two_segments_refused", "fn:obl2r_remote_test_one_defect_never_claims_readback", "fn:obl10_honest_src", "fn:obl10_empty_src", "fn:obl10_general_bin", "fn:obl10_general_scan_empty_and_print_kinds", "fn:obl10_general_scan_ignore_reason_gate", "fn:obl10_general_count_tests_languages", "fn:obl10_general_config_validate_and_fingerprint", "fn:obl10_general_manifest_anchor_and_canonical", "fn:obl10_general_scan_tree_honest_and_silent", "fn:obl10_general_verify_tree_drift", "fn:obl10_general_scan_rust_source_counts", "fn:obl10_general_bin_help_and_bad_arg", "fn:obl10_general_bin_honest_tree_counts", "fn:obl10_general_bin_silent_tree_fails_named", "fn:obl10_general_bin_missing_root_usage", "fn:obl10_behavioral_hash_known_answers", "fn:obl10_behavioral_globmatch_classes", "fn:obl10_behavioral_json_canonical", "fn:obl10_behavioral_py_helpers", "fn:obl10_cli_zero_test_tree_fails", "fn:obl10_cli_anchor_case_insensitive", "fn:obl10_cli_fingerprint_mismatch_fails", "fn:obl10_cli_macro_pin_exact_required", "fn:obl10_oracle_compare_snapshot_multiset", "fn:obl10_oracle_snapshot_read_trims_and_hashes", "fn:obl10_oracle_scan_source_python_js_go_kinds", "fn:obl10_oracle_count_tests_bom_and_other", "fn:obl10_obligations_argparse_int", "fn:obl10_obligations_gate_sorry_atoms", "fn:obl10_obligations_graph_nid", "fn:obl10_obligations_modes_py_round", "fn:obl10_obligations_repair_valid_segment_id", "fn:obl10_obligations_toml_parse", "fn:obl10_obligations_json_numbers", "fn:obl10_obligations_hash_glob_surface", "fn:obl10_partition_hash_length_residues", "fn:obl10_partition_glob_exhaustive_small", "fn:obl10_partition_json_depth_and_i64", "fn:obl10_partition_py_float_splitlines", "fn:obl10_scoped_json_i64_boundary_refusal", "fn:obl10_scoped_json_depth_cap", "fn:obl10_scoped_py_lower_repr_subset", "fn:obl10_scoped_glob_class_negation", "fn:obl11_json_obj_s_float_repr_cmp", "fn:obl11_py_os_error_and_now_stamps", "fn:obl11_modes_audit_baseline_roundtrip", "fn:obl11_modes_fuzz_harness_discovery_and_wrappers", "fn:obl11_repair_ledger_and_registry_segment_credit", "fn:obl11_gate_registry_report_clean_anchored", "fn:obl11_write_fingerprint_cache_scip_cargo", "fn:obl11_contract_build_record_unbound_links"]
  fnCount := 179
  itemCount := 181
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "112 rung-2 behavioral obligation tests beyond rung-1 two-per-segment plus 40 rung10 tests for segments 24-29 and 32-33, registered with target fn names and named planted fault per obligation, concrete expected values; rung10 expansion 2026-12-28: denominator item 31 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json)"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 39, std::process/process:: = 4, std::env/env:: = 12, Command:: = 2. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 138, .expect( = 9, panic!( = 7, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "Sampled checks, explicitly not completeness over the extracted-fn denominator; AtlasSelfBind count/presence binding at model level only, no Lean match for test logic; binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11"
  contractSha256 := "5a2d32a5e0e7f54bd444c3a84717f52d26f8d08793af1bc66e8c38e3c2510fa1"
  obligationCount := 8

theorem atlas_selfbind_tests_atlas_obligations_rung2_valid :
    Valid binding_tests_atlas_obligations_rung2 "87456ca7e62d5274d3f9eccb4d23558939134f05b5e2581edd1421e24ba9cbfc" "atlas_selfbind_tests_atlas_obligations_rung2_valid" 179 181 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_tests_atlas_partition_binding : Binding where
  segment := "tests_atlas_partition_binding"
  source := "crates/mizan-atlas-tools/tests/atlas_partition_binding.rs"
  sha256 := "b7b344b0134c89384ae3dcfae60ab457393bb61ab643820d2fd9416c19fd2e34"
  cardSha256 := "1fabd5524afa1f986efea70a17f45942ca68f97956fbcb22b08756a3edd1d9ff"
  level := "empirical-only"
  theoremName := "atlas_selfbind_tests_atlas_partition_binding_valid"
  items := ["mod:tables", "const:GEN_PYTHON", "const:GEN_UNICODE", "const:HASH_KAT", "const:HASH_CONTENT_KAT", "const:MAGIC_CPS", "const:SPLIT_BOUNDARY_CPS", "const:SPECIAL_SINGLE_CPS", "const:SPECIAL_KEYS", "const:SPECIAL_NAMES", "const:PAT_REPS", "const:NAME_REPS", "const:PAT_SPECIAL_ALPHA", "const:ASCII_PAT_NAMES", "const:ASCII_PAT_BITS", "const:GLOB_CROSS_BITS", "const:GLOB_SPECIAL_BITS", "const:CLASS_NAMES", "const:CLASS_REP_NAMES", "const:CLASS_SINGLE_BITS", "const:CLASS_RANGE_BITS", "const:CLASS_FORMS", "const:CLASS_FORMS_BITS", "const:JSON_NUM_BITS", "const:JSON_NUM_VALUES", "const:JSON_LIT_MUTATIONS", "const:JSON_LIT_BITS", "const:JSON_LIT_VALUES", "const:JSON_STRUCT_TEMPLATES", "const:JSON_STRUCT_BITS", "const:JSON_STRUCT_VALUES", "const:JSON_KEY_FORMS", "const:JSON_KEY_BITS", "const:JSON_KEY_VALUES", "const:JSON_INT_STRINGS", "const:JSON_INT_EXPECTED", "const:DUMPS_RAW_ASCII_RANGES", "const:DUMPS_RAW_PLAIN_RANGES", "const:SORT_PAIR_BITS", "const:FLOAT_MANTISSA_CLASSES", "const:FLOAT_REPRS", "const:LOWER_TABLE", "const:SIGMA_CASED_RANGES", "const:SIGMA_IGNORABLE_RANGES", "const:SIGMA_PRECEDING_RANGES", "const:REPR_RAW_RANGES", "const:REPR_X_RANGES", "const:REPR_U_RANGES", "const:REPR_BIG_RANGES", "const:REPR_SPECIAL", "const:CROSS_KEYS", "const:CROSS_HASHES", "fn:bit", "fn:in_ranges", "fn:scalars", "fn:strings_over", "fn:value_eq", "fn:set_hash", "enum:Tok", "fn:oracle_tokens", "fn:oracle_fnmatch", "fn:hash_input", "fn:abb01_sha256_partition", "fn:abb02_sha1_partition", "fn:abb03_glob_literal_question_exhaustive", "fn:abb04_glob_star_partition", "fn:abb05_glob_class_partition", "fn:canonical", "fn:abb06_json_parse_partition", "fn:oracle_escape_body", "fn:oracle_dumps", "fn:esc", "fn:write", "fn:abb07_json_dumps_partition", "fn:abb08_py_float_partition", "fn:oracle_splitlines", "fn:abb09_splitlines_partition", "fn:python_lower_single", "fn:abb10_lower_partition", "fn:declared_repr", "fn:python_repr_single", "fn:abb11_repr_partition", "fn:abb12_cross_hash_json_partition"]
  explanationItems := ["mod:tables", "const:GEN_PYTHON", "const:GEN_UNICODE", "const:HASH_KAT", "const:HASH_CONTENT_KAT", "const:MAGIC_CPS", "const:SPLIT_BOUNDARY_CPS", "const:SPECIAL_SINGLE_CPS", "const:SPECIAL_KEYS", "const:SPECIAL_NAMES", "const:PAT_REPS", "const:NAME_REPS", "const:PAT_SPECIAL_ALPHA", "const:ASCII_PAT_NAMES", "const:ASCII_PAT_BITS", "const:GLOB_CROSS_BITS", "const:GLOB_SPECIAL_BITS", "const:CLASS_NAMES", "const:CLASS_REP_NAMES", "const:CLASS_SINGLE_BITS", "const:CLASS_RANGE_BITS", "const:CLASS_FORMS", "const:CLASS_FORMS_BITS", "const:JSON_NUM_BITS", "const:JSON_NUM_VALUES", "const:JSON_LIT_MUTATIONS", "const:JSON_LIT_BITS", "const:JSON_LIT_VALUES", "const:JSON_STRUCT_TEMPLATES", "const:JSON_STRUCT_BITS", "const:JSON_STRUCT_VALUES", "const:JSON_KEY_FORMS", "const:JSON_KEY_BITS", "const:JSON_KEY_VALUES", "const:JSON_INT_STRINGS", "const:JSON_INT_EXPECTED", "const:DUMPS_RAW_ASCII_RANGES", "const:DUMPS_RAW_PLAIN_RANGES", "const:SORT_PAIR_BITS", "const:FLOAT_MANTISSA_CLASSES", "const:FLOAT_REPRS", "const:LOWER_TABLE", "const:SIGMA_CASED_RANGES", "const:SIGMA_IGNORABLE_RANGES", "const:SIGMA_PRECEDING_RANGES", "const:REPR_RAW_RANGES", "const:REPR_X_RANGES", "const:REPR_U_RANGES", "const:REPR_BIG_RANGES", "const:REPR_SPECIAL", "const:CROSS_KEYS", "const:CROSS_HASHES", "fn:bit", "fn:in_ranges", "fn:scalars", "fn:strings_over", "fn:value_eq", "fn:set_hash", "enum:Tok", "fn:oracle_tokens", "fn:oracle_fnmatch", "fn:hash_input", "fn:abb01_sha256_partition", "fn:abb02_sha1_partition", "fn:abb03_glob_literal_question_exhaustive", "fn:abb04_glob_star_partition", "fn:abb05_glob_class_partition", "fn:canonical", "fn:abb06_json_parse_partition", "fn:oracle_escape_body", "fn:oracle_dumps", "fn:esc", "fn:write", "fn:abb07_json_dumps_partition", "fn:abb08_py_float_partition", "fn:oracle_splitlines", "fn:abb09_splitlines_partition", "fn:python_lower_single", "fn:abb10_lower_partition", "fn:declared_repr", "fn:python_repr_single", "fn:abb11_repr_partition", "fn:abb12_cross_hash_json_partition"]
  fnCount := 30
  itemCount := 83
  proofMapLean := ["AtlasPartitionBinding.lean", "AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "12 tests, ABB-01..ABB-12 complete-partition binding on hash/globmatch/json/py: finite spaces exhaustive (all 1,112,064 Unicode scalars etc.), grammar spaces partitioned by production classes x bounds; Lean counterpart verified compiling 2026-12-28 (exit 0, 49 theorems, no sorryAx) proving partition completeness/disjointness+spec decisions/refutations; bound functions 11/33; rung10 expansion 2026-12-28: denominator item 32 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json)"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 0, std::process/process:: = 0, std::env/env:: = 0, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 12, .expect( = 0, panic!( = 19, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "Test file is empirical exhaustive differential vs shipped Rust+Python reference; grammar obligations complete only over locked production classes x declared bounds, not all strings; 22/33 functions unbound, no segment-wide claim; assumes Python 3.12.3/unicodedata 15.0.0 = intended spec, SHA collision resistance; binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11"
  contractSha256 := "8ea41162c95055f7f8991818dfa2ca86e817e8527767ba8efa6214edc84fb863"
  obligationCount := 4

theorem atlas_selfbind_tests_atlas_partition_binding_valid :
    Valid binding_tests_atlas_partition_binding "b7b344b0134c89384ae3dcfae60ab457393bb61ab643820d2fd9416c19fd2e34" "atlas_selfbind_tests_atlas_partition_binding_valid" 30 83 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_tests_atlas_scoped_binding : Binding where
  segment := "tests_atlas_scoped_binding"
  source := "crates/mizan-atlas-tools/tests/atlas_scoped_binding.rs"
  sha256 := "40b9fc8d924783c41bc9618325ab1465df04c0353fc66e20c75516169f3bc311"
  cardSha256 := "31d45a3e57c1d6b207a51dd6fc5c49133dbe58df3490b71b627dc592cf7eed53"
  level := "empirical-only"
  theoremName := "atlas_selfbind_tests_atlas_scoped_binding_valid"
  items := ["static:SUBDOMAINS", "static:ABB_07I_FORM0_ENSURE1_CHUNKS", "static:ABB_07I_FORM0_ENSURE0_CHUNKS", "static:ABB_07I_FORM1_ENSURE1_CHUNKS", "static:ABB_07I_FORM1_ENSURE0_CHUNKS", "static:ABB_09I_FORM0_CHUNKS", "static:ABB_09I_FORM1_CHUNKS", "static:ABB10II_EXCEPTIONS_SHA256", "fn:tables_dir", "fn:read_table", "fn:read_lines", "fn:bit", "fn:hex_decode", "fn:hex_encode", "struct:Sha256", "const:K256", "fn:new", "fn:block", "fn:update", "fn:hexdigest", "fn:sha256_hex_local", "struct:IdHash", "fn:new", "fn:add", "fn:finish", "struct:Diffs", "fn:new", "fn:case", "fn:finish", "fn:scalars", "fn:strings_upto", "fn:id_str", "fn:enc_list", "fn:ser_value", "fn:hash_content", "fn:abb_hash", "fn:abb01_sha256_finite_domain", "fn:abb02_sha1_finite_domain", "fn:fnmatch_cross", "fn:abb03_fnmatch_literal_finite_domain", "fn:abb04_fnmatch_star_finite_domain", "const:NAMED32", "fn:abb05_names", "fn:abb05_fnmatch_classes_finite_domain", "struct:ParseChecker", "fn:new", "fn:case", "fn:finish", "fn:mantissa_digits", "fn:abb06_parse_finite_domain", "fn:is_array", "fn:struct_text", "fn:nested", "fn:alternating", "fn:canonical_escape", "const:KEYS20", "fn:abb07_dumps_finite_domain", "fn:abb08_py_float_finite_domain", "fn:abb09_splitlines_finite_domain", "fn:abb10_lower_finite_domain", "fn:abb11_repr_finite_domain", "fn:cross_value", "fn:leaf", "fn:build", "fn:abb12_cross_finite_domain"]
  explanationItems := ["static:SUBDOMAINS", "static:ABB_07I_FORM0_ENSURE1_CHUNKS", "static:ABB_07I_FORM0_ENSURE0_CHUNKS", "static:ABB_07I_FORM1_ENSURE1_CHUNKS", "static:ABB_07I_FORM1_ENSURE0_CHUNKS", "static:ABB_09I_FORM0_CHUNKS", "static:ABB_09I_FORM1_CHUNKS", "static:ABB10II_EXCEPTIONS_SHA256", "fn:tables_dir", "fn:read_table", "fn:read_lines", "fn:bit", "fn:hex_decode", "fn:hex_encode", "struct:Sha256", "const:K256", "fn:new", "fn:block", "fn:update", "fn:hexdigest", "fn:sha256_hex_local", "struct:IdHash", "fn:new", "fn:add", "fn:finish", "struct:Diffs", "fn:new", "fn:case", "fn:finish", "fn:scalars", "fn:strings_upto", "fn:id_str", "fn:enc_list", "fn:ser_value", "fn:hash_content", "fn:abb_hash", "fn:abb01_sha256_finite_domain", "fn:abb02_sha1_finite_domain", "fn:fnmatch_cross", "fn:abb03_fnmatch_literal_finite_domain", "fn:abb04_fnmatch_star_finite_domain", "const:NAMED32", "fn:abb05_names", "fn:abb05_fnmatch_classes_finite_domain", "struct:ParseChecker", "fn:new", "fn:case", "fn:finish", "fn:mantissa_digits", "fn:abb06_parse_finite_domain", "fn:is_array", "fn:struct_text", "fn:nested", "fn:alternating", "fn:canonical_escape", "const:KEYS20", "fn:abb07_dumps_finite_domain", "fn:abb08_py_float_finite_domain", "fn:abb09_splitlines_finite_domain", "fn:abb10_lower_finite_domain", "fn:abb11_repr_finite_domain", "fn:cross_value", "fn:leaf", "fn:build", "fn:abb12_cross_finite_domain"]
  fnCount := 50
  itemCount := 65
  proofMapLean := ["AtlasScopedBinding.lean", "AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "12 LOCK4 finite-domain exhaustive differential tests over D' (ABB-01..12 minus out-of-i64 magnitude, depth>128, unpaired surrogates) plus i64 boundaries, duplicate-key and dual float-rendering oracles; Lean counterpart verified compiling 2026-12-28 (exit 0, 68 theorems, no sorryAx) proving domain cardinality/enumeration completeness/non-widening refutations only; rung10 expansion 2026-12-28: denominator item 33 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json)"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 15, std::process/process:: = 0, std::env/env:: = 2, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 35, .expect( = 7, panic!( = 9, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "Lean proves domain facts only, explicitly not shipped Rust behavior; nothing claimed outside D'; bound functions 11/33, 22/33 unbound; assumes Python 3.12.3 semantics on D' only; binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11"
  contractSha256 := "bb3bfadff3e121726a3722d52a2e13f909e24220868683515d8041f6a07af77e"
  obligationCount := 8

theorem atlas_selfbind_tests_atlas_scoped_binding_valid :
    Valid binding_tests_atlas_scoped_binding "40b9fc8d924783c41bc9618325ab1465df04c0353fc66e20c75516169f3bc311" "atlas_selfbind_tests_atlas_scoped_binding_valid" 50 65 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_src_atlas_fragment12 : Binding where
  segment := "src_atlas_fragment12"
  source := "crates/mizan-atlas-tools/src/atlas_fragment12.rs"
  sha256 := "30165643b66ce5bbbffa9b372078e60f931d20e1aa61d8c7e12696b2c01baab9"
  cardSha256 := "f9884ee065bd60c869ba583e6b0f96fd72a79fcf7227d65bb715718d26548867"
  level := "empirical-only"
  theoremName := "atlas_selfbind_src_atlas_fragment12_valid"
  items := ["const:FRAGMENT12_SOLVER_TIMEOUT_MS", "const:FRAGMENT12_PATH_CAP", "const:FRAGMENT12_STMT_CAP", "const:FRAGMENT12_NODE_CAP", "const:FRAGMENT12_BRANCH_DEPTH_CAP", "const:FRAGMENT12_BASELINE_TIMEOUT_SECS", "const:FRAGMENT12_SCOPE", "const:EXEC_CREDIT_DEMOTION_SCOPE", "struct:FragmentSite", "struct:Fragment12Report", "enum:Tok", "struct:Token", "fn:ident", "fn:is_punct", "fn:tokenize", "struct:FnDef", "struct:ConstDef", "struct:FileModel", "struct:CrateModel", "fn:tok_text", "fn:join_toks", "fn:match_delim", "fn:split_commas", "struct:ItemParser", "struct:Attrs", "fn:parse_items", "fn:record_use", "fn:walk", "fn:parse_fn", "fn:skip_angle", "fn:skip_item", "enum:Value", "fn:as_int", "fn:as_bool", "fn:render", "enum:Expr", "enum:Stmt", "struct:Block", "struct:ExprParser", "type:PResult", "fn:new", "fn:peek", "fn:peek_text", "fn:peek2_text", "fn:bump", "fn:expect_punct", "fn:node_id", "fn:parse_block", "fn:parse_block_inner", "fn:skip_type", "fn:parse_expr", "fn:parse_or", "fn:parse_and", "fn:parse_cmp", "fn:parse_add", "fn:parse_mul", "fn:parse_unary", "fn:parse_primary", "fn:parse_args", "fn:parse_postfix", "fn:parse_if", "fn:parse_expr_no_struct", "fn:parse_match", "fn:parse_fn_body", "fn:parse_expr_tokens", "const:INT_TYPES", "fn:type_range", "struct:CutFn", "struct:EvalCtx", "enum:Flow", "fn:val", "fn:check_range", "fn:eval_block", "fn:eval", "fn:eval_call", "fn:eval_helper", "fn:resolve_fn", "fn:clean_const_value", "fn:eval_const_expr", "fn:count_stmts", "fn:expr_stmts", "fn:branch_depth_expr", "fn:branch_depth_block", "fn:validate_cut_tree", "fn:validate_cut", "fn:validate_block", "fn:validate_expr", "fn:eval_cut", "fn:collect_constants_expr", "fn:collect_constants_block", "enum:RawKind", "struct:RawSite", "fn:in_ranges", "fn:literal_bool_at", "struct:Frame", "fn:scan_file_sites", "fn:is_dangerous_path", "fn:is_dangerous_call_name", "fn:is_dangerous_path_direct", "struct:CallOcc", "fn:find_calls", "fn:let_bindings", "fn:eval_oracle", "fn:eval_oracle_expr", "fn:subst_tokens", "struct:Baseline", "fn:analyze_assert", "fn:setup_violation", "fn:analyze_assert_once", "fn:collect_vars_block", "fn:collect_vars_expr", "fn:validate_result_expr", "fn:eval_predicate", "struct:SearchOut", "fn:search_witness", "fn:collect_rs_files", "fn:copy_tree", "fn:run_baseline", "fn:fragment_credit12_check", "mod:tests", "fn:check_case", "fn:root12_invariant_abs_loud", "fn:root12_forwarded_closure_loud", "fn:root12_guarded_identity_loud", "fn:root12_multiply_honest_passes_with_witness", "fn:root12_cut_unwrap_honest_passes_behaviour", "fn:root12_dead_hazard_loud_live_unwrap_behaviour", "fn:root12_clamp_middle_identity_loud_boundary_passes", "fn:root12_demotion_and_scope_constants"]
  explanationItems := ["const:FRAGMENT12_SOLVER_TIMEOUT_MS", "const:FRAGMENT12_PATH_CAP", "const:FRAGMENT12_STMT_CAP", "const:FRAGMENT12_NODE_CAP", "const:FRAGMENT12_BRANCH_DEPTH_CAP", "const:FRAGMENT12_BASELINE_TIMEOUT_SECS", "const:FRAGMENT12_SCOPE", "const:EXEC_CREDIT_DEMOTION_SCOPE", "struct:FragmentSite", "struct:Fragment12Report", "enum:Tok", "struct:Token", "fn:ident", "fn:is_punct", "fn:tokenize", "struct:FnDef", "struct:ConstDef", "struct:FileModel", "struct:CrateModel", "fn:tok_text", "fn:join_toks", "fn:match_delim", "fn:split_commas", "struct:ItemParser", "struct:Attrs", "fn:parse_items", "fn:record_use", "fn:walk", "fn:parse_fn", "fn:skip_angle", "fn:skip_item", "enum:Value", "fn:as_int", "fn:as_bool", "fn:render", "enum:Expr", "enum:Stmt", "struct:Block", "struct:ExprParser", "type:PResult", "fn:new", "fn:peek", "fn:peek_text", "fn:peek2_text", "fn:bump", "fn:expect_punct", "fn:node_id", "fn:parse_block", "fn:parse_block_inner", "fn:skip_type", "fn:parse_expr", "fn:parse_or", "fn:parse_and", "fn:parse_cmp", "fn:parse_add", "fn:parse_mul", "fn:parse_unary", "fn:parse_primary", "fn:parse_args", "fn:parse_postfix", "fn:parse_if", "fn:parse_expr_no_struct", "fn:parse_match", "fn:parse_fn_body", "fn:parse_expr_tokens", "const:INT_TYPES", "fn:type_range", "struct:CutFn", "struct:EvalCtx", "enum:Flow", "fn:val", "fn:check_range", "fn:eval_block", "fn:eval", "fn:eval_call", "fn:eval_helper", "fn:resolve_fn", "fn:clean_const_value", "fn:eval_const_expr", "fn:count_stmts", "fn:expr_stmts", "fn:branch_depth_expr", "fn:branch_depth_block", "fn:validate_cut_tree", "fn:validate_cut", "fn:validate_block", "fn:validate_expr", "fn:eval_cut", "fn:collect_constants_expr", "fn:collect_constants_block", "enum:RawKind", "struct:RawSite", "fn:in_ranges", "fn:literal_bool_at", "struct:Frame", "fn:scan_file_sites", "fn:is_dangerous_path", "fn:is_dangerous_call_name", "fn:is_dangerous_path_direct", "struct:CallOcc", "fn:find_calls", "fn:let_bindings", "fn:eval_oracle", "fn:eval_oracle_expr", "fn:subst_tokens", "struct:Baseline", "fn:analyze_assert", "fn:setup_violation", "fn:analyze_assert_once", "fn:collect_vars_block", "fn:collect_vars_expr", "fn:validate_result_expr", "fn:eval_predicate", "struct:SearchOut", "fn:search_witness", "fn:collect_rs_files", "fn:copy_tree", "fn:run_baseline", "fn:fragment_credit12_check", "mod:tests", "fn:check_case", "fn:root12_invariant_abs_loud", "fn:root12_forwarded_closure_loud", "fn:root12_guarded_identity_loud", "fn:root12_multiply_honest_passes_with_witness", "fn:root12_cut_unwrap_honest_passes_behaviour", "fn:root12_dead_hazard_loud_live_unwrap_behaviour", "fn:root12_clamp_middle_identity_loud_boundary_passes", "fn:root12_demotion_and_scope_constants"]
  fnCount := 94
  itemCount := 129
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Atlas-general root12 decidable-fragment F12 credit authority (mapped 2026-12-29): conjunctive credit conditions, loud unknown/out-of-fragment, credits_spent always 0, headline pass 0/11 fail 11/11 refused beside every claim"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 26, std::process/process:: = 29, std::env/env:: = 8, Command:: = 1. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 19, .expect( = 0, panic!( = 1, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean mirror claimed for this segment; executable tests/audits only, enumeration completeness not proven beyond enumerated candidates (declared in its scope string); level empirical-only, not upgraded by mapping"
  contractSha256 := "e5b117683ab4e4f9ca0e84ff0da63719366cb3108334076559fea0992974a3a6"
  obligationCount := 8

theorem atlas_selfbind_src_atlas_fragment12_valid :
    Valid binding_src_atlas_fragment12 "30165643b66ce5bbbffa9b372078e60f931d20e1aa61d8c7e12696b2c01baab9" "atlas_selfbind_src_atlas_fragment12_valid" 94 129 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_tests_atlas_depth16_targets : Binding where
  segment := "tests_atlas_depth16_targets"
  source := "crates/mizan-atlas-tools/tests/atlas_depth16_targets.rs"
  sha256 := "a5947217f10c7ef0f643a44b0f292e4d291c0e8a814aba1b9388a0583a8722fb"
  cardSha256 := "5ad501b11aeb581a6ef59a5ba462a8ddf23dab8c4299b9cea23a84a6a993b239"
  level := "empirical-only"
  theoremName := "atlas_selfbind_tests_atlas_depth16_targets_valid"
  items := ["fn:depth16_s07_patterns_mode", "fn:depth16_s24_passed_except_test_denominator", "fn:depth16_s07_audit_baseline_mode"]
  explanationItems := ["fn:depth16_s07_patterns_mode", "fn:depth16_s24_passed_except_test_denominator", "fn:depth16_s07_audit_baseline_mode"]
  fnCount := 3
  itemCount := 3
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Co-authored targeted tests rung atlasdepth16 (mapped 2026-12-29): one direct-call test per selected uncovered target with concrete expected literal; header records B3 fails honestly, nothing counted progress"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 4, std::process/process:: = 4, std::env/env:: = 4, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 0, .expect( = 6, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "Tests only; no theorem claim; selection pool supplied 3 targets against 68 required per header"
  contractSha256 := "8a14b8b7d2b6100ef76ed176ac93f808f72c540d55480d964f6476f09cee183b"
  obligationCount := 4

theorem atlas_selfbind_tests_atlas_depth16_targets_valid :
    Valid binding_tests_atlas_depth16_targets "a5947217f10c7ef0f643a44b0f292e4d291c0e8a814aba1b9388a0583a8722fb" "atlas_selfbind_tests_atlas_depth16_targets_valid" 3 3 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_mizan_small_tools_src_reproduce_atlas : Binding where
  segment := "mizan_small_tools_src_reproduce_atlas"
  source := "crates/mizan-small-tools/src/reproduce_atlas.rs"
  sha256 := "6ebb92b5ce00a3ccc2505799387ab7b3830b0d9e1371126e785a8b0003d81846"
  cardSha256 := "d08dab227eba5f5df91234d68a48e960947a2a6aef15bf6c6920770fc5263160"
  level := "interface-only"
  theoremName := "atlas_selfbind_mizan_small_tools_src_reproduce_atlas_valid"
  items := ["const:BUNDLE_FILES", "const:LEAN_FILES", "fn:sha256_file", "fn:write_manifest", "fn:is_hex64", "fn:verify_manifest", "fn:find_lean", "fn:run_capture", "fn:run"]
  explanationItems := ["const:BUNDLE_FILES", "const:LEAN_FILES", "fn:sha256_file", "fn:write_manifest", "fn:is_hex64", "fn:verify_manifest", "fn:find_lean", "fn:run_capture", "fn:run"]
  fnCount := 7
  itemCount := 9
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Small Python tools converted to Rust (next31); differential vs Python, one declared float last-digit case"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 10, std::process/process:: = 4, std::env/env:: = 12, Command:: = 2. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 3, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "fb61e8af0e4e2af63bf502944f97fceaa039d78162bf352712ec5a99e6289375"
  obligationCount := 4

theorem atlas_selfbind_mizan_small_tools_src_reproduce_atlas_valid :
    Valid binding_mizan_small_tools_src_reproduce_atlas "6ebb92b5ce00a3ccc2505799387ab7b3830b0d9e1371126e785a8b0003d81846" "atlas_selfbind_mizan_small_tools_src_reproduce_atlas_valid" 7 9 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_mizan_small_tools_src_bin_reproduce_atlas : Binding where
  segment := "mizan_small_tools_src_bin_reproduce_atlas"
  source := "crates/mizan-small-tools/src/bin/reproduce_atlas.rs"
  sha256 := "c7af458bcbed68f0200013ddca8ce72c30dfd515d40600942e02a5e918712fef"
  cardSha256 := "79ae48dd96783573bb2881493d7865d2a3fd68442c1d2497857a7f65c2093f1f"
  level := "interface-only"
  theoremName := "atlas_selfbind_mizan_small_tools_src_bin_reproduce_atlas_valid"
  items := ["fn:main"]
  explanationItems := ["fn:main"]
  fnCount := 1
  itemCount := 1
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Small Python tools converted to Rust (next31); differential vs Python, one declared float last-digit case"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 2, std::process/process:: = 10, std::env/env:: = 2, Command:: = 0. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 0, .expect( = 0, panic!( = 0, todo!/unimplemented! = 0. Not proven panic-free; no panic-freedom claim."
  gap := "No Lean model; equivalence evidence is differential testing only; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor"
  contractSha256 := "fecfa87772bb46b95c852bae605441fbf0c6135145c52912ddb454adb8a460cf"
  obligationCount := 4

theorem atlas_selfbind_mizan_small_tools_src_bin_reproduce_atlas_valid :
    Valid binding_mizan_small_tools_src_bin_reproduce_atlas "c7af458bcbed68f0200013ddca8ce72c30dfd515d40600942e02a5e918712fef" "atlas_selfbind_mizan_small_tools_src_bin_reproduce_atlas_valid" 1 1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def binding_mizan_gates_a_src_bin_check_atlas_selfbind : Binding where
  segment := "mizan_gates_a_src_bin_check_atlas_selfbind"
  source := "crates/mizan-gates-a/src/bin/check_atlas_selfbind.rs"
  sha256 := "8b0a4c3fe651b99e1a7bb5c4c974a257a41ea01d19b5897face33145edbbd261"
  cardSha256 := "b744220d6751c0293a609ecc0776e71d80b2f1ba61248e46fa3ac122dad88e03"
  level := "interface-only"
  theoremName := "atlas_selfbind_mizan_gates_a_src_bin_check_atlas_selfbind_valid"
  items := ["const:LEAN_FILE", "const:REGISTRY_REL", "const:EXPLANATION_REL", "const:LEAN_REL", "const:ANCHOR_REL", "const:OBLIGATIONS_REL", "const:ANCHOR_SCHEMA", "const:ANCHOR_NOTE", "const:LEGACY_ANCHOR_NOTE", "const:OBLIGATIONS_SCHEMA", "const:GENESIS_PREV", "const:DENOMINATOR", "const:OUTSIDE_DENOMINATOR", "const:OUTSIDE_NOTE", "const:SCOPE", "const:CLAIM_SCOPE", "const:PRE", "const:GENERAL_THEOREMS", "const:TAIL_THEOREMS", "struct:Seg", "fn:slug", "fn:is_ident_start", "fn:is_ident", "fn:take_word", "fn:extract_line", "fn:extract_items", "fn:count_occurrences", "fn:effects_text", "fn:panic_text", "fn:contract_value", "fn:explanation", "fn:lean_quote", "fn:lean_list", "fn:lean_text", "fn:registry_text", "fn:explanation_text", "struct:Built", "fn:get_str", "fn:get_usize", "fn:strict_keys", "fn:strip_rust_comments_strings", "fn:test_fn_body_stripped", "fn:contains_word", "type:ObligationsLoad", "fn:load_obligations", "fn:build", "fn:strip_lean_comments", "fn:lean_structural_errors", "const:ANCHOR_FIELDS", "fn:file_sha256", "fn:anchor_snapshot", "fn:anchor_root", "fn:anchor_entry_value", "fn:anchor_verify_chain", "fn:anchor_load", "fn:anchor_verify", "enum:Mode", "fn:run", "fn:main", "mod:tests", "fn:extracts_all_kinds_and_qualifiers", "fn:extractor_fn_shape_probes_match_declared_scope", "fn:forged_external_anchor_objects_refuse_fail_closed", "fn:slug_derives_from_source_path", "fn:lib_segment_has_mod_items_not_empty", "fn:lean_quote_escapes", "fn:structural_check_rejects_sorry_and_missing_prints", "fn:anchor_chain_verifies_and_tamper_fails", "fn:effects_and_panic_counts_are_syntactic"]
  explanationItems := ["const:LEAN_FILE", "const:REGISTRY_REL", "const:EXPLANATION_REL", "const:LEAN_REL", "const:ANCHOR_REL", "const:OBLIGATIONS_REL", "const:ANCHOR_SCHEMA", "const:ANCHOR_NOTE", "const:LEGACY_ANCHOR_NOTE", "const:OBLIGATIONS_SCHEMA", "const:GENESIS_PREV", "const:DENOMINATOR", "const:OUTSIDE_DENOMINATOR", "const:OUTSIDE_NOTE", "const:SCOPE", "const:CLAIM_SCOPE", "const:PRE", "const:GENERAL_THEOREMS", "const:TAIL_THEOREMS", "struct:Seg", "fn:slug", "fn:is_ident_start", "fn:is_ident", "fn:take_word", "fn:extract_line", "fn:extract_items", "fn:count_occurrences", "fn:effects_text", "fn:panic_text", "fn:contract_value", "fn:explanation", "fn:lean_quote", "fn:lean_list", "fn:lean_text", "fn:registry_text", "fn:explanation_text", "struct:Built", "fn:get_str", "fn:get_usize", "fn:strict_keys", "fn:strip_rust_comments_strings", "fn:test_fn_body_stripped", "fn:contains_word", "type:ObligationsLoad", "fn:load_obligations", "fn:build", "fn:strip_lean_comments", "fn:lean_structural_errors", "const:ANCHOR_FIELDS", "fn:file_sha256", "fn:anchor_snapshot", "fn:anchor_root", "fn:anchor_entry_value", "fn:anchor_verify_chain", "fn:anchor_load", "fn:anchor_verify", "enum:Mode", "fn:run", "fn:main", "mod:tests", "fn:extracts_all_kinds_and_qualifiers", "fn:extractor_fn_shape_probes_match_declared_scope", "fn:forged_external_anchor_objects_refuse_fail_closed", "fn:slug_derives_from_source_path", "fn:lib_segment_has_mod_items_not_empty", "fn:lean_quote_escapes", "fn:structural_check_rejects_sorry_and_missing_prints", "fn:anchor_chain_verifies_and_tamper_fails", "fn:effects_and_panic_counts_are_syntactic"]
  fnCount := 44
  itemCount := 69
  proofMapLean := ["AtlasSelfBind.lean"]
  pre := "Caller supplies inputs in the shapes this segment's public interface accepts; no stronger precondition is proven here."
  post := "Atlas self-binding gate: deterministic regeneration and byte-for-byte verification of registry, explanation and lean/AtlasSelfBind.lean for the 36 named denominator segments (33 mizan-atlas-tools + reproduce_atlas x2 in mizan-small-tools items 34-35 + this gate segment as item 36 of 36; denominator lock v2 rung10 expansion 2026-12-28 superseding the 26-segment lock v1), 230 registered behavioral obligations (at least 4 per segment, at least 8 in each segment with at least 50 extracted fn, distinct body-named target fn floor 90 with naming-inflation guard, obligations lock v3; redo2 history 15/52) validated against executable tests and planted faults, strict-schema append-only hash-chain anchor in proof-map/atlas-anchor.json verified fail-closed on every gate run (a non-null external_anchor object is refused whatever root it claims, pending Mohamed external-anchor decision; the anchor note is pinned to the exact canonical text (pre-expansion 26-segment note accepted as exact historical string until the rung10 append), historical entries keep their own denominator size in segments/root and the latest must match the current denominator, a forged or missing note refuses), wired in CI traceability"
  effects := "Syntactic occurrences in source text (may include comments, strings and tests; not an effect proof and not effect completeness): std::fs/fs:: = 38, std::process/process:: = 6, std::env/env:: = 6, Command:: = 2. No effect-freedom claim."
  panic := "Syntactic occurrences in source text (may include comments, strings and tests): .unwrap( = 7, .expect( = 2, panic!( = 4, todo!/unimplemented! = 2. Not proven panic-free; no panic-freedom claim."
  gap := "Model-level binding plus sampled behavioral obligations plus local hash-chain anchor only: syntactic extraction scope declared in the registry (option A; a string/comment line matching the shape would count as a phantom, rung8 inventory over the then-26 found exactly 4 and all were removed by byte-identical string reflow, 0 known phantoms in those 26; the 10 rung10 expansion segments have not had that phantom inventory), no Rust=Lean execution proof, no code-correctness proof, obligations are sampled checks not completeness; the anchor detects a coordinated rewrite of the bound set only while the anchor file is intact, no external root is verified against any outside system, and external publication of an anchor root is pending Mohamed decision (no key generated in his identity)"
  contractSha256 := "f825ba3e8c171a511709927721748ca5a4e908cbda722f05c944702974b70ce3"
  obligationCount := 9

theorem atlas_selfbind_mizan_gates_a_src_bin_check_atlas_selfbind_valid :
    Valid binding_mizan_gates_a_src_bin_check_atlas_selfbind "8b0a4c3fe651b99e1a7bb5c4c974a257a41ea01d19b5897face33145edbbd261" "atlas_selfbind_mizan_gates_a_src_bin_check_atlas_selfbind_valid" 44 69 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def allTheoremNames : List String := ["atlas_selfbind_src_argparse_valid", "atlas_selfbind_src_atlas_contract_valid", "atlas_selfbind_src_atlas_gate_valid", "atlas_selfbind_src_atlas_graph_valid", "atlas_selfbind_src_atlas_impact_valid", "atlas_selfbind_src_atlas_items_valid", "atlas_selfbind_src_atlas_modes_valid", "atlas_selfbind_src_atlas_premise_valid", "atlas_selfbind_src_atlas_repair_valid", "atlas_selfbind_src_atlas_toml_valid", "atlas_selfbind_src_atlas_write_valid", "atlas_selfbind_src_bin_atlas_remote_diff_valid", "atlas_selfbind_src_bin_code_atlas_valid", "atlas_selfbind_src_bin_gen_code_map_valid", "atlas_selfbind_src_globmatch_valid", "atlas_selfbind_src_hash_valid", "atlas_selfbind_src_json_valid", "atlas_selfbind_src_lib_valid", "atlas_selfbind_src_py_valid", "atlas_selfbind_src_toml_valid", "atlas_selfbind_tests_atlas_cli_valid", "atlas_selfbind_tests_atlas_repair_valid", "atlas_selfbind_tests_ported_atlas_remote_diff_valid", "atlas_selfbind_src_atlas_general_gate_valid", "atlas_selfbind_src_bin_atlas_general_gate_valid", "atlas_selfbind_tests_atlas_behavioral_binding_valid", "atlas_selfbind_tests_atlas_general_gate_cli_valid", "atlas_selfbind_tests_atlas_general_gate_oracle_valid", "atlas_selfbind_tests_atlas_obligations_valid", "atlas_selfbind_tests_atlas_obligations_lib_valid", "atlas_selfbind_tests_atlas_obligations_rung2_valid", "atlas_selfbind_tests_atlas_partition_binding_valid", "atlas_selfbind_tests_atlas_scoped_binding_valid", "atlas_selfbind_src_atlas_fragment12_valid", "atlas_selfbind_tests_atlas_depth16_targets_valid", "atlas_selfbind_mizan_small_tools_src_reproduce_atlas_valid", "atlas_selfbind_mizan_small_tools_src_bin_reproduce_atlas_valid", "atlas_selfbind_mizan_gates_a_src_bin_check_atlas_selfbind_valid"]
def allSegments : List String := ["src_argparse", "src_atlas_contract", "src_atlas_gate", "src_atlas_graph", "src_atlas_impact", "src_atlas_items", "src_atlas_modes", "src_atlas_premise", "src_atlas_repair", "src_atlas_toml", "src_atlas_write", "src_bin_atlas_remote_diff", "src_bin_code_atlas", "src_bin_gen_code_map", "src_globmatch", "src_hash", "src_json", "src_lib", "src_py", "src_toml", "tests_atlas_cli", "tests_atlas_repair", "tests_ported_atlas_remote_diff", "src_atlas_general_gate", "src_bin_atlas_general_gate", "tests_atlas_behavioral_binding", "tests_atlas_general_gate_cli", "tests_atlas_general_gate_oracle", "tests_atlas_obligations", "tests_atlas_obligations_lib", "tests_atlas_obligations_rung2", "tests_atlas_partition_binding", "tests_atlas_scoped_binding", "src_atlas_fragment12", "tests_atlas_depth16_targets", "mizan_small_tools_src_reproduce_atlas", "mizan_small_tools_src_bin_reproduce_atlas", "mizan_gates_a_src_bin_check_atlas_selfbind"]
def allFnCounts : List Nat := [7, 57, 25, 115, 8, 22, 75, 20, 20, 21, 55, 20, 34, 17, 6, 4, 26, 0, 18, 18, 9, 15, 20, 439, 6, 33, 20, 229, 84, 9, 179, 30, 50, 94, 3, 7, 1, 44]
def allItemCounts : List Nat := [10, 79, 34, 138, 10, 28, 83, 28, 31, 23, 59, 31, 45, 20, 6, 5, 32, 18, 21, 20, 9, 15, 23, 561, 10, 36, 21, 487, 86, 9, 181, 83, 65, 129, 3, 9, 1, 69]

theorem theorem_names_nodup : allTheoremNames.Nodup := by decide
theorem segments_nodup : allSegments.Nodup := by decide
theorem segment_count : allSegments.length = 38 := by decide
theorem total_fn_count : allFnCounts.sum = 1840 := by decide
theorem total_item_count : allItemCounts.sum = 2518 := by decide

/-- Refutation: model-level Valid does not imply code correctness. -/
theorem valid_does_not_imply_code_correctness :
    ¬ ∀ (b : Binding) (s t : String) (f i : Nat) (Correct : Binding → Prop),
        Valid b s t f i → Correct b := by
  intro h
  exact h binding_src_argparse _ _ _ _ (fun _ => False) atlas_selfbind_src_argparse_valid

/-- Refutation: model-level Valid does not imply Rust = Lean. -/
theorem valid_does_not_imply_rust_eq_lean :
    ¬ ∀ (b : Binding) (s t : String) (f i : Nat) (RustEqLean : Prop),
        Valid b s t f i → RustEqLean := by
  intro h
  exact h binding_src_argparse _ _ _ _ False atlas_selfbind_src_argparse_valid

/-- Refutation: Valid does not imply the explanation text is true;
completeness of the item list is bound, truth of prose is not. -/
theorem valid_does_not_imply_explanation_true :
    ¬ ∀ (b : Binding) (s t : String) (f i : Nat)
        (ExplanationTrue : Binding → Prop),
        Valid b s t f i → ExplanationTrue b := by
  intro h
  exact h binding_src_argparse _ _ _ _ (fun _ => False) atlas_selfbind_src_argparse_valid

/-- Refutation: Valid binds that obligations are registered, not
that they pass; execution evidence is the wired test run. -/
theorem valid_does_not_imply_obligations_pass :
    ¬ ∀ (b : Binding) (s t : String) (f i : Nat)
        (ObligationsPass : Binding → Prop),
        Valid b s t f i → ObligationsPass b := by
  intro h
  exact h binding_src_argparse _ _ _ _ (fun _ => False) atlas_selfbind_src_argparse_valid

#print axioms tamper_hash_invalid
#print axioms borrowed_theorem_invalid
#print axioms missing_item_invalid
#print axioms extra_explanation_item_invalid
#print axioms empty_pre_invalid
#print axioms empty_post_invalid
#print axioms empty_effects_invalid
#print axioms empty_panic_invalid
#print axioms empty_gap_invalid
#print axioms fn_count_mismatch_invalid
#print axioms item_count_mismatch_invalid
#print axioms unbound_proof_map_invalid
#print axioms obligation_count_zero_invalid
#print axioms coordinated_rewrite_rebinds
#print axioms atlas_selfbind_src_argparse_valid
#print axioms atlas_selfbind_src_atlas_contract_valid
#print axioms atlas_selfbind_src_atlas_gate_valid
#print axioms atlas_selfbind_src_atlas_graph_valid
#print axioms atlas_selfbind_src_atlas_impact_valid
#print axioms atlas_selfbind_src_atlas_items_valid
#print axioms atlas_selfbind_src_atlas_modes_valid
#print axioms atlas_selfbind_src_atlas_premise_valid
#print axioms atlas_selfbind_src_atlas_repair_valid
#print axioms atlas_selfbind_src_atlas_toml_valid
#print axioms atlas_selfbind_src_atlas_write_valid
#print axioms atlas_selfbind_src_bin_atlas_remote_diff_valid
#print axioms atlas_selfbind_src_bin_code_atlas_valid
#print axioms atlas_selfbind_src_bin_gen_code_map_valid
#print axioms atlas_selfbind_src_globmatch_valid
#print axioms atlas_selfbind_src_hash_valid
#print axioms atlas_selfbind_src_json_valid
#print axioms atlas_selfbind_src_lib_valid
#print axioms atlas_selfbind_src_py_valid
#print axioms atlas_selfbind_src_toml_valid
#print axioms atlas_selfbind_tests_atlas_cli_valid
#print axioms atlas_selfbind_tests_atlas_repair_valid
#print axioms atlas_selfbind_tests_ported_atlas_remote_diff_valid
#print axioms atlas_selfbind_src_atlas_general_gate_valid
#print axioms atlas_selfbind_src_bin_atlas_general_gate_valid
#print axioms atlas_selfbind_tests_atlas_behavioral_binding_valid
#print axioms atlas_selfbind_tests_atlas_general_gate_cli_valid
#print axioms atlas_selfbind_tests_atlas_general_gate_oracle_valid
#print axioms atlas_selfbind_tests_atlas_obligations_valid
#print axioms atlas_selfbind_tests_atlas_obligations_lib_valid
#print axioms atlas_selfbind_tests_atlas_obligations_rung2_valid
#print axioms atlas_selfbind_tests_atlas_partition_binding_valid
#print axioms atlas_selfbind_tests_atlas_scoped_binding_valid
#print axioms atlas_selfbind_src_atlas_fragment12_valid
#print axioms atlas_selfbind_tests_atlas_depth16_targets_valid
#print axioms atlas_selfbind_mizan_small_tools_src_reproduce_atlas_valid
#print axioms atlas_selfbind_mizan_small_tools_src_bin_reproduce_atlas_valid
#print axioms atlas_selfbind_mizan_gates_a_src_bin_check_atlas_selfbind_valid
#print axioms theorem_names_nodup
#print axioms segments_nodup
#print axioms segment_count
#print axioms total_fn_count
#print axioms total_item_count
#print axioms valid_does_not_imply_code_correctness
#print axioms valid_does_not_imply_rust_eq_lean
#print axioms valid_does_not_imply_explanation_true
#print axioms valid_does_not_imply_obligations_pass
