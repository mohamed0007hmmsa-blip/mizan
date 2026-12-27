# Atlas qualification pack (C13/C14/C15/C20/C6/C7 evidence)

Historical-scope note (2026-12-26): this pack qualified the Python Atlas. That implementation and its 183-test suite are archived (SHA-256 manifest); the shipped Atlas is the Rust `crates/mizan-atlas-tools` conversion, differentially tested against the Python original (64/73 fixture cases equal modulo tracebacks, 9 declared divergences) with CLI regression tests in `tests/atlas_cli.rs` — narrower than the archived suite, declared. References below to `code_atlas.py` / `test_code_atlas.py` are the historical qualification record, not current shipped files. Premise stats now delegate to the Rust `check_premise_registry` bin (`crates/gates-b`).

Analogue only: Mizan is not airborne/automotive software; no
DO-178C/ISO 26262/Common Criteria certification is claimed or
implied. The standards supply the *shape* of honest evidence:
declared scope, denominator, TCB, use envelope, per-use-case
classification. Decision-table logic is formalised in
`AtlasCriteriaProofs.lean` (78 theorems after 2026-12-24 round 7, Lean 4.36.0, 0 sorryAx).

## C14 — TI/TD classification per use case (the missing artefact)

TI (Tool Impact): TI2 = erroneous output can violate a Mizan
integrity requirement (false proof coverage, missed dependent,
false drift verdict feeding a publish/claim gate); TI1 = it cannot
(output is advisory/isolated, or independently rechecked before
any claim). TD (error Detection): TD1 = high (independent gate
recomputes/checks), TD2 = medium (validator + tests, same team),
TD3 = low (sole checker, no independent check).

| # | Use case (entry point) | TI | TD | TCL | Argument |
|---|---|---|---|---|---|
| U1 | Graph build + validate_graph (`build`, every build/cache hit) | 2 | 2 | **TCL2** | Feeds coverage/impact claims; validator is same-codebase (not independent), unit+fuzz evidence exists |
| U2 | Proof-coverage / deviation verdict (`deviation_report`, cards) | 2 | 2 | **TCL2** | False "covered" hides a gap; premise registry + proof-map gates partially independent |
| U3 | Impact query for change decisions (`impact`, `--impact`) | 2 | 2 | **TCL2** | Missed dependent = dangerous direction; differential-tested vs brute closure |
| U4 | Drift/baseline audit (`build_security_audit`, `--audit/--baseline`) | 2 | 2 | **TCL2** | False "unchanged" hides drift; hash premise declared |
| U5 | Premise-binding stats (`premise_stats`) | 2 | 1 | **TCL1** | Delegates to the Rust `check_premise_registry` bin (formerly `check_premise_registry.py`); Atlas only surfaces its verdict (independent checker) |
| U6 | Suggestions (`build_suggestions`, `--suggestions`) | 1 | 3 | **TCL1** | Labelled unproven, validator enforces never-claimed-proven; TI1 by isolation — rises to TI2 if any consumer feeds claims |
| U7 | Fuzz plan, build only (`build_fuzz_plan`, `--fuzz-plan`) | 1 | 3 | **TCL1** | Executes nothing; ranking advisory |
| U8 | Fuzz execution (`run_fuzz_plan`, `--run-fuzz`) | 2 | 2 | **TCL2** | Executes allowlisted cargo-test in analysed repo; allowlist validator + timeout; wrong command = code execution risk |
| U9 | Search / definitions (`fast_search`, `definition_search`) | 1 | 2 | **TCL1** | Navigation aid; no claim rests on it alone |
| U10 | Similar / patterns / SVG / summary (projections) | 1 | 3 | **TCL1** | Declared lossy projections, never source of truth |
| U11 | SCIP compiler-precision edges (`parse_scip`, `--scip/--run-scip`) | 2 | 3 | **TCL3** | rust-analyzer semantics trusted (TCB), parser fuzzed but extraction correctness not independently checked — highest classification, declared |
| U12 | Extraction-link inference (`infer_extraction_links`) | 2 | 2 | **TCL2** | Guessed proof link would falsify coverage; ambiguity = no edge + declared |
| U13 | Cache (`build_cached`) | 2 | 1 | **TCL1** | Fingerprint + validate_graph on every hit; tamper rebuilds (tested) |
| U14 | Baseline writing (`--write-baseline`) | 2 | 2 | **TCL2** | Written baseline becomes future drift truth; explicit opt-in only |

Counts: TCL1 6/14, TCL2 7/14, TCL3 1/14 (partition; Lean
`count_partition`). No use case is unclassified: 14/14.
Qualification method per TCL2/TCL3 (ISO 26262 analogue):
validation of the software tool (this pack: Lean + differential +
fuzz + mutation + coverage) + increased confidence from use
(recorded runs with denominators). TCL3 (U11) additionally needs,
before compiler-precision edges carry a headline claim: an
independent SCIP differential (second indexer or rust-analyzer
version cross-check) — open item, declared.

Refutations (Lean): TD alone does not determine TCL
(`td_alone_not_determine`), TI alone does not
(`ti_alone_not_determine`), one TI2/TD3 use case breaks an
all-TCL1 claim (`one_bad_usecase_breaks_all_tcl1`) — hence
per-use-case, never one level for "Atlas".

## C13 — Operational requirements (TOR analogue) + known problems

Operational requirements (each traced to evidence in REPORT.md):
OR1 precision label on every edge, never silently upgraded;
OR2 ambiguity ⇒ no edge + declared record; OR3 validator on every
build/cache hit; OR4 fail-loud on malformed config/manifest/SCIP/
baseline; OR5 deterministic canonical output; OR6 suggestions/
fuzz-plan isolated from claims; OR7 execution only via allowlist
opt-in; OR8 caps labelled with exact counts.
Known-problems register: REPORT.md §Bugs (this round) + Team C
§1 (22 fixed defects, each with regression test 55/55).
Use envelope: Python 3.12 stdlib only; schema v8; config as
documented in module docstring; SCIP producer name/version recorded
in stats when present in the index (absence reported as None); filesystem case-sensitive assumed (case tricks tested on
Linux; case-insensitive FS untested — declared).

## C15 — Per-component assurance labels (EAL analogue, not EAL)

Graph laws (impact/SCC/framing/validator contract): formally
modelled + kernel-checked (195 product theorems + 25 criteria
theorems) — highest. Parsers (Cargo/use/SCIP/card): fuzzed +
differential, not formally verified — middle. Regex item/theorem
extraction: feature matrix with silent misses found this round —
lowest, declared. SCIP semantics: trusted TCB. Never one level
for the whole tool.

## C20 — Guideline enforcement plan (MISRA analogue)

| Claim rule | Decidable? | Enforcement | Evidence |
|---|---|---|---|
| Precision labels ∈ declared set | yes | validate_graph every build | validator mutations 400/400 |
| No dangling edge conducts impact | yes | validator + impact guard | S5/S6, unit tests |
| Ambiguity ⇒ no guessed edge | yes (declared cases) | code + declared records | ambiguity battery |
| Framing injective pre-hash | yes | Lean + fuzz | 12,001/12,001 (Team C) |
| Suggestions never proven | yes | validator | MC/DC table 4/4 |
| Proof card really certifies segment | **no (Rice)** | human review only | refuted absolute |
| Duplicate safely deletable | **no (Rice)** | test+proof gate | refuted absolute |
Deviations: none recorded this round; any future deviation needs
rationale + risk + authorisation entry here.

## C6 — Definition correspondence (summary)

Lean `ImpactWithin/Reach` ↔ `impact()` reverse closure (differential
500/500 monotonicity, Team C 300/300 closure); `EndpointsInNodes` ↔
`validate_graph`; `frameSeq` ↔ `_fingerprint` framing; `DeclaredLink`
↔ `parse_proof_links` intended set; precision/recall counts ↔
planted corpus. Known divergences: Python regex extraction has no
Lean model; SCIP semantics trusted; impact same-unit expansion is
declared semantics, modelled only abstractly. Full per-definition
table remains partial (human sign-off open).

## C7 — TCB inventory

Lean 4.36.0 kernel + axioms actually used (propext/Quot.sound/
Classical.choice; 0 sorryAx, axiom prints parsed); Python 3.12
stdlib (tomllib, hashlib, re, json); SHA-256 collision resistance
(premise, never theorem); rust-analyzer/SCIP producer when
compiler precision claimed (producer recorded in stats; semantics still trusted); Cargo/TOML
semantics for manifest identity (differential vs cargo metadata);
filesystem (case-sensitive, symlink behaviour fail-loud tested);
64-bit truncated IDs with runtime collision guard (fail-loud).

## Update 2026-12-23 (Team F, schema v8)

The read-only round's proposed patches B1–B7 were applied and
regression-tested (66/66 unit tests; attack battery 89/89, was
78/89): extraction feature matrix 27/27 (const/async/unsafe/extern
qualifiers, same-line impl/mod declarations, `#[cfg]`/`@[simp]`
attributes, private/protected, unicode names, BOM), declared
`extraction_misses` denominator, unknown impact/similar queries
fail loud, baseline errors are ValueError, dependencies outside
root and unreadable premise registry are declared/framed, SCIP
producer name/version recorded in `stats.scip.producer`, default
proof-card glob also matches `proof/*.md`, every cap carries
shown/total/cap, and build scaling was fixed exact-preservingly
(shared impact index; synthetic 1,000-file build 16.57s → 1.5s,
250/500/1000 = 0.89/1.01/1.5s). Product Lean: CodeAtlasProofs
195 theorems + AtlasCriteriaProofs 56 theorems (25 at that round), Lean 4.36.0,
0 sorryAx in either file.

### C19 except-site disposition (13/13 audited)

| Site | Behaviour | Class |
|---|---|---|
| manifest TOML ×3 | ValueError naming manifest | fail-loud |
| UTF-8 decode | replacement counted in stats/node | declared-lossy |
| workspace dep outside root | name fallback + (build path) `dependencies_outside_root` stat | declared |
| path dep outside root | `dependencies_outside_root` stat | declared |
| extraction config TOML | ambiguity record, no edge | declared |
| baseline read/JSON | ValueError naming path | fail-loud |
| fuzz timeout | status `timeout`, no verdict | declared |
| premise registry unreadable (fingerprint) | framed into fingerprint; build premise_stats fail-loud | declared+fail-loud |
| corrupt cache | rebuild, validate_graph on hit | fail-safe |
| cache write OSError | ignored; cache is regenerable only | fail-safe |

No silent site remains in this audit; unknown sites are open by
definition and the fault-injection battery is the guard.

### C22 feature matrix (measured, attack S9)

Detected 27/27 planted forms (Rust qualifiers/attributes/inline
impl+mod, Lean private/attribute/unicode) and commented forms
correctly absent. Remaining declared gaps: macro-generated
declarations and name-on-next-line forms are not extracted; they
surface in `stats.extraction_misses` when declaration-like.
Full Rust/Lean grammar coverage is **not** claimed.

### C23 caps and scale

Every capped output carries shown/total/cap (suggestions,
compression candidates, fuzz targets, gap-signal examples,
summary truncations, line-text truncation flag+char count).
Termination: iterative SCC/impact; adversarial probes (2MB line
2.6s, 2,000-branch use tree 0.5s, 50k comment opens 0.5s) inside
30s budgets. Scaling after the shared-index fix is near-linear
on the synthetic series above; larger-repo behaviour beyond
1,001 files is extrapolation, declared.

### C11 collision budget (64-bit truncated IDs)

Birthday pairs n(n−1)/2 over 2^64: n=9,763 → P≈2.6e-12;
n=39,875 → P≈4.3e-11; n=100,000 → P≈2.7e-10; n=1,000,000 →
P≈2.7e-8. The runtime full-digest registry turns any collision
into a loud error, so the residual risk is a failed build,
never a silent merge. Lean: `pair_count_unbounded` refutes
collision-freedom at all n for any fixed width.

## Update 2026-12-23 (Team4, schema v9)

Partial criteria upgraded where honestly possible; absolute
100% remains refuted (Rice).  Evidence pack:
`~/workspace/mizan-complete-next2-20261223/team4-atlas/`
(audits/differential/planted/coverage_mcdc/mutation/fuzz scripts
+ JSON, all denominators exact).

- Extraction (C22): feature matrix 34/34 planted forms (was
  24/34 on this matrix): `union`, `macro_rules!`, Lean
  `abbrev`/`class`/`instance`, `noncomputable`/`partial`/
  `unsafe` modifiers now extracted; `static mut Y` extracts Y
  (was silently "mut"); keyword names (`static fn`,
  `theorem def` on hostile lines) rejected to declared
  extraction misses (fuzz 20,000 lines, bad names 0).
  Anonymous `instance :` stays a declared miss.  Full grammar
  still not claimed (Lean `matrix_not_grammar`).
- Planted P/R (C3): 60 segments + 10 decoy cards: card→Lean
  precision 60/60, recall 60/60; Rust items 190/190 both ways,
  decoy comment/string declarations correctly absent.
- Differential (C8/C18/C25): impact vs spec BFS 2000/2000
  (wrong no-expansion variant differs 1369/2000, so agreement
  is not vacuous), SCC vs brute 2000/2000, validator vs spec
  3000/3000, systematic_patterns vs spec 1000/1000,
  Bray–Curtis 5000/5000, varint 5027/5027 + hostile 5/5 raise,
  `_key` framing 512/512, 0 collisions.  External reproduction
  still open (Lean `agreement_not_equality`).
- Coverage/MC-DC (C16): 96 tests, line 2721/3128 = 86.99%,
  branch outcomes 1727/2224 = 77.65%; 8 executable MC/DC
  decisions, every condition independent (fuzz allowlist
  128-row table included).  Coverage <100% declared.
- Audits (C6/C7/C19/C23): 73 top-level functions classified
  16 Lean-modelled / 27 differential / 43 tests-fuzz-only
  (overlap declared), 0 unclassified; TCB imports 15 stdlib,
  0 bare eval/exec/compile, subprocess.run 2 sites
  (allowlisted fuzz + rust-analyzer), 0 environ refs;
  except handlers 13/13 dispositioned, 0 bare, 2 pass-only
  (cache rebuild/write, fail-safe); constant-cap slices 29/29
  audited, extraction-miss and gap-signal truncations now
  carry chars+truncated flags (schema v9).
- Security fix (C24/C1): auto-discovered `index.scip` is now
  used only for the product root; a foreign `--root` no longer
  inherits another tree's compiler-precision label.
- Lean: CodeAtlasProofs 195 + AtlasCriteriaProofs 37 theorems
  (12 new: cap labelling, collision guard, P/R, disposition
  partition, OR trace, agreement/matrix/registry refutations),
  Lean 4.36.0 exit 0, 0 sorryAx, 37/37 + 195/195 axiom prints.

- Mutation (C17): all 533 claim-path candidates over 31
  functions, full suite per mutant, killed 418/533; 115
  survivors dispositioned in the evidence pack
  (mutation_final.json), mostly int-boundary/equivalent.

## Update 2026-12-23 (Team4 round 2, registries)

### C6 spec registry (machine-checked completeness)

Every top-level function of `code_atlas.py` has exactly
one row: spec sentence + evidence class (L = Lean-modelled,
D = differential spec model, T = tests/fuzz).  Completeness
is checked by `audits2.py` against the AST (rows = functions,
no duplicates, no extras).  This closes spec *completeness/
traceability* in scope; whether a spec sentence is the
*right* spec remains human judgement (declared open).

| Function | Spec | Evidence |
|---|---|---|
| `_cargo_binary` | cargo from PATH or declared fallbacks or None | D+T |
| `_clone_candidates` | repeated normalized line windows with counts, capped | D+T |
| `_crate_for_rel` | rel path -> owning crate by longest manifest prefix | D+T |
| `_decl_like` | line looks declaration-like after stripping (miss denominator) | D+T |
| `_declared_item_names` | distinctive declared names by language allowlist | D+T |
| `_decode_lossy` | bytes -> (text, replacement count); valid U+FFFD counts 0 | D+T |
| `_exact_match_index` | lowercased name/path/suffix -> node ids | D+T |
| `_exact_name_mentions` | Lean names occurring as whole file-name tokens only | D+T |
| `_excluded` | rel path excluded iff VCS/target dir component or exclude glob matches | D+T |
| `_expand_use_tree` | use tree -> [(path segments, alias)] incl nested/alias/glob | L+D+T |
| `_extraction_fingerprints` | hax/aeneas/charon markers present in text | D+T |
| `_fields` | protobuf field iterator; truncated/wrong wire fails loud | L+D+T |
| `_fingerprint` | length-framed content hash of all build inputs incl side inputs | L+T |
| `_fuzz_harnesses` | discovered cargo-test harnesses from file text | D+T |
| `_gap_signals` | unsafe/sorry/axiom textual counts with capped labelled examples | D+T |
| `_glob_files` | sorted unique files matching globs minus excludes; non-dir root fails loud | D+T |
| `_harness_for` | harness covering a path/crate or None | D+T |
| `_impact_index` | precomputed adjacency; duplicate ids fail loud, dangling edges skipped | D+T |
| `_impact_with_index` | impact BFS over precomputed index, depth-exact rows | L+D+T |
| `_inline_items` | inline declarations after { or ; on stripped text, position order, keyword names rejected | D+T |
| `_item_match` | first declaration (kind,name) on a line or None; comment/string decoys absent | D+T |
| `_items_match` | all deduplicated declarations on a line, order preserved | D+T |
| `_key` | length-framed join of parts, injective pre-hash | L+D+T |
| `_linked_rust_lean_pairs` | D4 edges -> linked (rust, lean) path pairs | D+T |
| `_manifest_index` | root -> manifest dir to (package, manifest) index | D+T |
| `_manifest_package` | Cargo.toml path -> package name or declared absence | D+T |
| `_module_parts` | rel path -> (crate, module parts) best-effort layout | D+T |
| `_norm_item_name` | lowercase alphanumeric-only normalization | D+T |
| `_packed_ints` | packed varint list decode, exact consumption | L+T |
| `_resolve_item_path` | path segments -> unique item id or None on ambiguity | D+T |
| `_resolve_unique_path` | candidate -> unique suffix match or declared ambiguity | D+T |
| `_sccs` | Tarjan SCCs size>1 or self-loop, deterministic order, iterative | L+D+T |
| `_strip_lean_comments_and_strings` | blank Lean comments/strings preserving length and newlines | D+T |
| `_strip_rust_comments_and_strings` | blank Rust comments/strings/chars preserving length and newlines | D+T |
| `_toml_strings` | all strings in nested TOML value | D+T |
| `_valid_item` | (kind,name) kept iff name not a language keyword | D+T |
| `_validate_fuzz_command` | allowlist cargo test -p crate --test stem --locked exactly | D+T |
| `_varint` | protobuf varint decode; >10 bytes fails loud | L+D+T |
| `_workspace_dependency_map` | workspace label -> package name; bad tables/paths fail loud | D+T |
| `audit_baseline_document` | graph -> {schema 1, files hash map} | D+T |
| `bray_curtis_similarity` | 1 - sum|a-b|/sum(a+b) in [0,1]; domain fails loud | L+D+T |
| `build` | root -> validated multidimensional graph dict, precision-labelled | D+T |
| `build_cached` | fingerprint-checked JSON cache; corrupt/tampered rebuilds | D+T |
| `build_fuzz_plan` | ranked fuzz targets, capped labelled, executes nothing | D+T |
| `build_security_audit` | drift/signals/baseline partition with denominators | D+T |
| `build_suggestions` | unproven suggestions only, never claimed proven, capped | D+T |
| `definition_search` | declaration lines for exact name, decoys excluded | D+T |
| `deviation_report` | layering/cycles/uncertified exact lists; count = sum of parts | L+D+T |
| `directed_pattern_vector` | in/out degree vectors concatenated, fixed order | D+T |
| `fast_search` | exact line search, stable ids, truncation labelled | D+T |
| `impact` | reverse reachability with same-unit expansion; bad query/depth/dims fail loud | L+D+T |
| `infer_extraction_links` | extraction links only on strong evidence; ambiguity declared, no edge | D+T |
| `is_local_symbol` | SCIP symbol is local iff 'local ' prefix | D+T |
| `load_audit_baseline` | baseline JSON -> {path: sha256}; schema/shape errors fail loud | D+T |
| `load_config` | config dict/file -> validated cfg; unknown keys, escaping patterns, duplicate crate_order fail loud | D+T |
| `main` | CLI queries/writes; search fast path, foreign-root SCIP guard | D+T |
| `nid` | kind:64-bit hash prefix; collision vs full digest fails loud | L+D+T |
| `parse_cargo_dependencies` | manifest -> [(label, package, kind)] via detailed parser | D+T |
| `parse_cargo_dependencies_detailed` | manifest -> dep records with written path; bad path/package fails loud | D+T |
| `parse_proof_links` | card -> (intended, mentions); negation never intended | L+D+T |
| `parse_scip` | SCIP index -> documents/occurrences/symbols; wire errors fail loud | D+T |
| `parse_scip_metadata` | SCIP producer name/version/args or declared None absence | D+T |
| `pattern_vector` | degree by dimension in fixed order | D+T |
| `premise_stats` | delegate premise registry check; unconfigured {} , missing fails loud | D+T |
| `relative_score` | scale/(scale+deviation) in (0,1]; domain fails loud | L+D+T |
| `run_fuzz_plan` | execute allowlisted harnesses only; statuses declared, tail capped | D+T |
| `run_scip` | invoke rust-analyzer scip; failure/missing output raises | D+T |
| `similar` | files ranked by directed fingerprint similarity, exact target resolution | D+T |
| `summary` | capped labelled summary; no machine-local config path | D+T |
| `svg` | 2d/3d/impact-risk projection; unknown mode fails loud | D+T |
| `symbol_node_id` | local/multi-def symbols scoped, others global; stable nid | D+T |
| `systematic_patterns` | crate dominant-dimension patterns at count/share thresholds | L+D+T |
| `target_root` | document path -> Cargo target root for multi-def scoping | D+T |
| `validate_graph` | structural invariant checker; every violation listed, fail loud | L+D+T |

### C7 TCB registry (machine-checked enumeration)

Trusted computing base, enumerated over the static surface
of `code_atlas.py` and checked by `audits2.py`: every import,
every subprocess site, and the absence of eval/exec/compile/
__import__/environ/network imports is counted from the AST,
not asserted from memory.  Trust in the listed components
themselves is declared, not eliminated.

| Component | Role | Count/site |
|---|---|---|
| Python 3.12 stdlib imports | whole runtime surface | 15 modules (AST) |
| subprocess.run | allowlisted fuzz + rust-analyzer scip | 2 sites (AST) |
| bare eval/exec/compile/__import__ | dynamic code execution | 0 sites (AST) |
| importlib exec_module | loads premise checker (same directory) | 1 site (AST) |
| os.environ | environment input | 0 refs (AST) |
| network imports (socket/urllib/http) | network access | 0 imports (AST) |
| SHA-256 (hashlib) | ids, fingerprint, drift | collision resistance = premise |
| Lean 4.36.0 kernel | proof checking | axioms printed, 0 sorryAx |
| rust-analyzer / SCIP producer | compiler-precision edges | producer recorded in stats |
| Cargo/TOML semantics (tomllib) | manifest identity | differential vs cargo metadata |
| filesystem | case-sensitive assumed, symlinks fail-loud tested | declared |
| 64-bit truncated IDs | node identity | runtime collision guard fail-loud |

### C21 known-problem registry (machine-checked)

Every known defect below names its regression test;
`audits2.py` checks each test exists in `test_code_atlas.py`
and the suite passes.  Unknown problems are open by
definition; the fuzz/differential batteries are the guard.

| Known problem | Regression test |
|---|---|
| static mut extracted name 'mut' | `test_extraction_new_forms_and_static_mut_name` |
| missing union/macro_rules/abbrev/class/instance forms | `test_extraction_new_forms_and_static_mut_name` |
| keyword names minted on hostile lines | `test_keyword_names_rejected_both_languages` |
| foreign-root auto-discovered SCIP mislabelled compiler precision | `test_foreign_root_ignores_auto_discovered_scip` |
| unlabelled display truncations | `test_cap_truncation_flags_present` |
| char-literal raw newline shifted strip line numbers | `test_strip_functions_exact` |
| cache tamper served stale graph | `test_cache_tamper_rebuilds` |
| dangling edge conducted impact | `test_impact_dangling_edge_does_not_conduct` |
| ambiguous basename guessed an edge | `test_ambiguous_basename_declared_no_edge` |
| negated proof evidence emitted a link | `test_negated_evidence_emits_no_link` |
| suggestion claimed as proven | `test_mcdc_layering_each_condition_independent` |
| unknown impact query masqueraded as no dependents | `test_unknown_queries_and_baseline_fail_loud` |
| fuzz command flag-like names executed | `test_fuzz_command_rejects_flag_like_names` |
| local SCIP symbols merged across documents | `test_scip_compiler_precision` |
| substring proof-name manufactured a link | `test_proof_label_negation_is_mention_only` |

## Update 2026-12-24 (Team4 round 4, partial 4)

Evidence pack: `~/workspace/mizan-next-selfdirect-20261224/team4-atlas/`
(coverage3/differential3/fuzz3/reproduce3/atlas_mizan/drift_repair
scripts + JSON, own denominators, no prior verify scripts).

- C16 coverage: 163 tests (136 + 27 round-4 error/ambiguity/CLI
  tests); line 3094/3129 = 98.88% (own bytecode-line denominator,
  validated: pre-round hit count 2926 reproduced exactly), arc
  4034/4336 = 93.04% (static-arc denominator, exception arcs
  unmodelled). Uncovered 35 lines dispositioned: 9 provably
  unreachable given call order (manifest re-reads in
  `_workspace_dependency_map`/build D2 after `_manifest_index`
  raises first; declared-text upgrade arm, accept order is
  declared-first; `unique_best` empty arm), rest reachable but
  untested (run_scip failure, CLI --run-scip/auto-SCIP arms,
  cache-write OSError, type_definition relationship) or
  `__main__`. <100% still declared; C16 stays partial.
- C6/C8 evidence upgrade: 8 spec rows T -> D+T by independent
  differential models (`_crate_for_rel` 560/560, `_excluded`
  400/400, `_toml_strings` 270/270, `_module_parts` 320/320,
  `_resolve_unique_path` 240/240, `_linked_rust_lean_pairs`
  200/200, `_extraction_fingerprints` 320/320, `symbol_node_id`
  properties 11/11; wrong-variant controls differ on every
  oracle). Tests-only rows 38/73 -> 30/73. Spec adequacy
  judgement + human sign-off still open (Lean
  `differential_not_adequacy`); Python=Lean extraction still
  not proven. C6/C8 stay partial, upgraded.
- Strip semantic oracle (C8/C18): planted declarations inside
  comments/strings vanish, outside survive, length/newlines
  preserved: Rust+Lean 1200/1200. Hostile SCIP 4000 cases
  (92 parsed / 3908 ValueError / 0 other), hostile config 3000
  (866 loaded / 2134 ValueError / 0 other), random workspaces
  40/40 deterministic rebuild + reflexive impact.
- C25: fresh-copy reproduction under clean environment
  (`python3 -I tools/test_code_atlas.py`): 6/6 files
  hash-identical, 163/163 tests OK, Lean criteria exit 0
  56/56 axiom prints 0 sorryAx, synthetic build deterministic
  byte-identical. `REPRODUCE.md` added for an external party.
  External reproduction still open (Lean
  `internal_runs_not_external`); C25 stays partial, upgraded.
- Lean: AtlasCriteriaProofs 49 -> 56 theorems (unreachable-line
  accounting, evidence-upgrade accounting, differential-not-
  adequacy, hash-repair-not-reclassification,
  internal-not-external, planted-oracle accounting), exit 0,
  56/56 axiom prints, 0 sorryAx.
- Atlas verifies Mizan (schema v9, 131s): 93 Rust / 93 Lean /
  92 cards at build, deviation_count 1 (uncarded
  tier_b_mirrors.rs), layering 0, cycles 0, lean unlinked
  21/93, drift 14/92, signals unsafe/sorry/axiom 0/0/0 over
  128,329 Rust + 76,464 Lean lines, extraction_misses 296
  declared, premise discharged 23/73, links fresh 149/153,
  stale 4, errors 2 (binding-team surface, declared).
- Drift repair: 14/14 drifted segments re-read vs cards,
  counts/hash updated (hash-stability guarded), helpers.rs
  downgraded direct-model -> partial-model (grew 257 -> 538
  lines with unmirrored helpers), tier_b_mirrors card added
  partial-model (571 lines, 4 Lean files). Proof-map gate
  after repair: 93/93 segments, PROOF MAP OK exit 0.
  Hash repair proves no classification (Lean
  `hash_repair_not_reclassification`); concurrent teams may
  re-drift segments after this snapshot.

## Update 2026-12-24 (Team5 round 5, partial 4 named scope)

Evidence pack: `~/workspace/mizan-next2-selfdirect-20261224/team5-atlas/`
(coverage5/differential5/fuzz5/reproduce5/atlas_mizan5 scripts +
JSON, own denominators, no prior verify scripts). Product files
touched: `test_code_atlas.py` (+13 tests, 163 -> 176),
`AtlasCriteriaProofs.lean` (56 -> 62 theorems), this file,
`REPRODUCE.md` counts. `code_atlas.py` unchanged.

- C16 line coverage CLOSED in named scope: raw 3122/3129 =
  99.78% (own sys.monitoring denominator, pre-round 3094/3129
  reproduced exactly). Missed 7/3129 = 6 provably unreachable
  + 1 entrypoint: manifest re-read raise x3 (eager
  `_manifest_package` default in `dict.get` raises first, even
  under the race the arm guards), `unique_best` empty arm
  (rows non-empty by construction), impact `expand`
  seen-continue (callers exclude seen; starts deduplicated),
  fingerprint seen-continue (`_glob_files` dedups rels in one
  call), `sys.exit(main())` verified in a subprocess
  (`--help` exit 0), not in-process. Reachable in-process
  3122/3122 = 100%. Raw-denominator 100% refuted in Lean
  (`round5_raw_not_full`). Branch/arc coverage not re-measured
  this round (round 4: 4034/4336); no branch claim.
- C6/C8 upgraded, still partial: 25 spec rows T -> D+T by
  independent generator/brute-force oracles, 4038/4038 cases
  (clone 300, declared names 300, exact index 300, fuzz
  harnesses 300, harness-for 400, gap signals 200, glob/
  manifest/manifest-index/workspace-map/load-config/definition/
  fast search 60 each + 8 invalid configs, cargo deps 300+300,
  SCIP 300 + metadata 300, similar 200, premise 2, cargo
  binary 1, run-fuzz 100, run-scip 3, summary 100, svg 4,
  suggestions 200). Tests-only rows 30/73 -> 5/73, the
  composites `build`, `build_cached`, `build_fuzz_plan`,
  `infer_extraction_links`, `main`. Spec adequacy + human
  sign-off (C6) and Python=Lean extraction proof (C8) remain
  open; differential agreement is not proof (Lean
  `round5_differential_not_proof`).
- Fuzz: hostile SCIP 4000 (77 parsed / 3923 declared errors /
  0 other), SCIP metadata 2000 (62/1938/0), config 3000
  (841/2159/0), manifest 2000 (19/1981/0), random workspaces
  30/30 deterministic + validator-clean, strip planted
  1200/1200.
- C25 upgraded, still partial: fresh-copy clean-env
  (`python3 -I`, PYTHONHASHSEED varied) 7/7 files
  hash-identical, 176/176 tests OK, Lean criteria 62/62 and
  CodeAtlasProofs 195/195 axiom prints, 0 sorryAx. No external
  party has run it (Lean `round5_internal_not_external`).
- Atlas verifies Mizan (schema v9, 149.7s): 93 Rust / 96 Lean /
  93 cards, nodes 10964, edges 12072, deviation_count 0,
  layering 0, cycles 0, rust without card 0/93, lean without
  proof link 17/96, drift 11/93 matched 82/93 unchecked 0
  (concurrent teams editing; not repaired here, cards are not
  Atlas-owned), signals unsafe/sorry/axiom 0/93, 0/96, 0/96,
  extraction_misses 303 declared, premise discharged 28/73,
  links fresh 172/172, errors 0.
- Verdict: closed-in-scope 22/25 (C16 line scope), partial
  3/25 (C6, C8, C25), missing 0/25. Absolute 100% remains
  refuted.

## Update 2026-12-24 (Team5 round 6, remaining 3)

Evidence pack: `~/workspace/mizan-next3-selfdirect-20261224/team5-atlas/`
(composite6/fuzz6/reproduce6/atlas_mizan6 scripts + JSON, own
denominators, no prior verify scripts). Product files touched:
`code_atlas.py` (1-line infer fix, below), `test_code_atlas.py`
(+1 test, 176 -> 177), `AtlasCriteriaProofs.lean` (62 -> 68
theorems), this file (5 registry rows T -> D+T), `REPRODUCE.md`
(sealed-bundle procedure, test count).

- Composite planted/generator oracles, 440/440 cases, wrong-variant
  controls differ on every oracle: `infer_extraction_links`
  240/240 (12 planted evidence-tier scenarios x 20: explicit,
  explicit-ambiguous, explicit-negated, config ok/weak, mutual+
  fingerprint, no-fingerprint, tie, not-mutual, off, existing-pair,
  non-unique names), `build` 60/60 planted trees (exact rust/lean/
  item/node denominators, deterministic rebuild, validator-clean),
  `build_cached` 40/40 vs uncached-build oracle (cold/warm/tampered/
  corrupt/source-change), `build_fuzz_plan` 60/60 planted inputs
  (denominator excludes tests/, cap labelling, score = sum of
  components, sorted, never claimed proven, executes nothing),
  `main` 40/40 CLI contract (search/definitions/audit/fuzz-plan
  exit 0, exact denominators).
- Defect found by the infer oracle and fixed: a pair accepted via
  extraction config also carried a tier-3 ambiguity record
  `item_matches_without_tool_fingerprint` with
  `action: no_edge_emitted` for the same pair — contradictory
  records. Fix is one condition on the existing line
  (`and (best_rust, lean_rel) not in accepted`), so the C16 line
  denominator is unchanged; regression test
  `test_infer_config_link_no_contradictory_ambiguity`. Tie/not-mutual
  ambiguity records beside an accepted link for a different pair
  remain declared semantics, not repaired here.
- Registry: 73 rows = D+T 57, L+D+T 14, L+T 2, **T-only 0/73**
  (was 5/73). Differential rows 71/73, Lean-modelled rows 16/73.
- C6 CLOSED in named scope: spec completeness + traceability +
  differential/Lean evidence for 73/73 functions. Spec *adequacy*
  (whether each sentence is the right spec) and human sign-off are
  outside this scope and remain open (Lean
  `round6_registry_not_adequacy`); no adequacy claim is made.
- C8 upgraded, still partial: every function now has differential
  or Lean evidence, composites included, but Python = Lean-model
  extraction correspondence is still not proven (Lean
  `round6_composite_not_extraction_proof`). Finite agreement is
  not equality.
- C25 upgraded, still partial, with impossibility in scope: sealed
  7-file bundle with SHA-256 manifest, fresh-copy clean-env run
  (tests + both Lean files), 1-byte tamper detected by manifest.
  Internal runs cannot manufacture an external witness (Lean
  `round6_internal_not_external`); C25 closes only on an outside
  party's reported run, which this round cannot obtain (no upload).
- Confirmation fuzz (fresh seed): hostile SCIP 4000 (23 parsed /
  3977 declared / 0 other), SCIP metadata 2000 (11/1989/0), config
  2000 (10/1990/0), manifest 2000 (7/1993/0), infer fuzz 500/500
  deterministic + no contradictory ambiguity, random workspaces
  30/30 deterministic + validator-clean.
- Lean: AtlasCriteriaProofs 62 -> 68 theorems, CodeAtlasProofs 195,
  exit 0, 0 sorryAx (counts in evidence pack).
- Atlas verifies Mizan (schema v9, 115.3s, concurrent teams
  editing): 94 Rust / 97 Lean / 94 cards, nodes 11007, edges
  12118, deviation_count 0, layering 0, cycles 0, rust without
  card 0/94, lean without proof link 16/97, drift 10/94
  (matched 84/94, unchecked 0; reported, not repaired — cards
  are not Atlas-owned), signals unsafe 0/94, sorry 0/97,
  axiom 0/97, extraction_misses 303 declared, extraction-link
  ambiguities 19 declared, inferred links 0. Measurement, not
  proof.
- Verdict: closed-in-scope 23/25 (C6 registry scope added),
  partial 2/25 (C8, C25), missing 0/25. Absolute 100% remains
  refuted; C6 adequacy, C8 extraction proof, C25 external run are
  the named remainders outside the closed scopes.

## Update 2026-12-24 (Team5 round 7, C8/C25)

Evidence pack: `~/workspace/mizan-next4-selfdirect-20261224/team5-atlas/`
(audit7/exhaustive7/mutation7/fuzz7/reproduce7/coverage7 scripts +
JSON, own denominators, no prior verify scripts). Product files
touched: `code_atlas.py` (extraction/build/strip fixes below, new
`_inline_items`), `test_code_atlas.py` (+6 tests, 177 -> 183),
`AtlasCriteriaProofs.lean` (68 -> 78 theorems), this file
(registry 73 -> 74 rows), `REPRODUCE.md`, new
`code-atlas/reproduce_atlas.py` (turnkey C25 runner; its functions
are outside the `code_atlas.py` registry scope, declared).

- Audit defects found and fixed (planted probes 8/10 divergences
  before, 0/10 after; each with a regression test):
  (1) `build` minted items from multi-line block-comment interiors
  (raw lines) while `definition_search` used stripped lines — 29
  false Lean items in the product tree, 0 Rust, 0 added by the fix;
  build now extracts from stripped text and also finds same-line
  comment-then-declaration forms. (2) Inline extraction order was
  pattern order, not position order (`{ macro_rules! m {} ; fn f()
  {} }` returned `fn` first), and a keyword-named first inline
  match hid later valid declarations. (3) Lean names absorbed
  closing punctuation (`theorem a}` -> `a}`, `theorem a,` -> `a,`).
  (4) Rust escape char literals (`'\''`, `'\\'`, `'\n'`) were not
  blanked whole. (5) Inline `#[attr] macro_rules!` was missed
  (found by the exhaustive domain below, 4/41371 cases).
- C8 CLOSED in named exhaustive-finite-domain scope: 11 domains
  enumerated completely, 335163 cases, 0 mismatches against
  independently written spec models, wrong-variant controls differ
  on every domain: Rust extraction token sequences length <= 4
  (41371), Lean extraction (22621), all graphs on 3 nodes SCC
  (512) and impact x query x depth (6144), `_key` injectivity
  tuples length <= 3 (9723), varint and fields/packed all 1-2 byte
  inputs (65792 + 65792), Bray-Curtis/relative-score grid (771),
  strip Lean length <= 6 (55987) and Rust length <= 5 (66430),
  validator mutation catalog (20/20 rejected, valid accepted).
  Equality on those domains is proven by complete enumeration;
  correspondence outside them (full grammar, Python = Lean model
  in general) remains differential evidence only and open (Lean
  `round7_exhaustive_not_everywhere`).
- Mutation: 16/16 source mutants killed by the full 183-test
  suite (5 round-7 fix reversions + 11 core claim-path mutants).
- Fuzz (fresh seed 2026122407): hostile SCIP 4000 (87 parsed /
  3913 declared / 0 other), SCIP metadata 2000 (49/1951/0),
  config 2000 (702/1298/0), manifest 2000 (29/1971/0), strip
  invariants 8000/8000, extraction invariants 8000/8000, random
  SCC 600/600, random workspaces 30/30 deterministic +
  validator-clean + no comment items.
- Coverage re-measured: 3128/3135 hit, missed 7 (manifest
  re-read raise x3, `unique_best` empty arm, impact expand
  seen-continue, fingerprint seen-continue, `sys.exit(main())`
  subprocess-verified) — same unreachable/entrypoint classes as
  round 5/6; reachable in-process 3128/3128. Registry: 74 rows =
  D+T 58, L+D+T 14, L+T 2, T-only 0/74.
- C25 cannot close here, proven, and made turnkey: internal runs
  contain no external witness by closure (Lean
  `round7_internal_closure_no_external`,
  `round7_runner_not_self_certifying`); no internal procedure
  manufactures an outside party. Sealed bundle is now 8 files
  with `reproduce_atlas.py`: manifest write/verify, clean-env
  tests, both Lean files, one JSON report; missing Lean is
  incomplete, never a pass. Internal fresh-copy run: manifest
  8/8, tamper battery 11/11 detected (1-byte flip in each of 8
  files, missing file, malformed manifest, missing entry),
  tests 183/183, Lean 78 + 195 axiom prints, 0 sorryAx,
  labelled `external: false`. C25 closes only on an outside
  party's reported run.
- Atlas verifies Mizan (schema v9, 85.6s, concurrent teams
  editing): 96 Rust / 100 Lean / 95 cards, nodes 11325, edges
  12455, items 11024, deviation_count 1 (uncarded
  `crates/engine-audit/src/eprocess.rs`, concurrent-team surface,
  reported not repaired), layering 0, cycles 0, lean without
  proof link 17/100, drift 3/95 (matched 92/95), signals
  unsafe/sorry/axiom 0, extraction_misses 61 declared (was 303
  before the clean-line fix: comment-prose lines no longer count
  as code misses), extraction-link ambiguities 21 declared,
  inferred links 0, premise discharged 28/73, links fresh
  172/172, errors 0, validator violations 0. Measurement, not
  proof.
- Verdict: closed-in-scope 24/25 (C8 exhaustive-domain scope
  added), partial 1/25 (C25 external run), missing 0/25.
  Absolute 100% remains refuted; named remainders: C6 spec
  adequacy + human sign-off, C8 correspondence outside the
  exhaustive domains, C25 external reproduction.
