# Mizan (ميزان) — Quality Certificate


> **Supersession note (updated 2026-12-22):**
> counts below are the historical 2026-12-18 issuance record.
> Current Lean corpus: 70 files, 3,248 theorems, 65,189
> lines, 2,708 `#print axioms` lines (`lean/INDEX.md` is the
> audited index; `Master.lean` imports 63 modules in total —
> Foundation plus 62 of the 65 family files).
> `RustCorrespondence.lean` is now 172 theorems and models
> `Violations::validate`, form-map exactness, checked scoring,
> i64 saturation and degenerate-task verdicts. Proptest is
> 36,864 configured cases/run, not 32,768. There are now 11
> Kani harnesses; the 2026-12-20 edits/additions have not been
> re-run (Kani not installed in the audit environment), so the
> 4 verified / 17,133-check counts below are historical for
> pre-edit code, not current
> proof. See `research/rust-lean-correspondence-audit-20261220.md`.

Issued 2026-12-18 on evidence below. This certificate states
exactly what was proven, what was bounded-proven on code, and
what was tested with counts. It does not claim more.

Layout/scope note (docs correction, same date): all paths below
are relative to the repository root, which is the Cargo workspace
root — there is no `rust/` subdirectory in the published layout.
The workspace has **10 crates** under `crates/` (the original nine
plus `engine-extensions`, added before the v0.1.0 release); the
evidence counts below were recorded on the scope stated in each
section and are kept as recorded, not silently re-scoped to the
tenth crate. Lean proofs live in `lean/` at the root; toolchain
pin `leanprover/lean4:v4.36.0` (carried by the
`lean-toolchain` files); one-command proof check from the root:
`sh lean/build.sh`.

## Standard

Checkable standard, no superlative claimed: sensitive areas (verdict, scoring, uniqueness, generator
correctness) carry formal proof; remaining code is reviewed by
random attack / fuzz / property tests — experimental proof as
certified quality evidence.

## Sensitive areas — unbounded Lean proof (all finite sizes)

Model mirrors Rust algorithm structure step-for-step; induction,
no size bound. Compile evidence (Lean 4.36.0, exit 0, 0 sorryAx):

- `lean/RustCorrespondence.lean` — 108 theorems, 2,095 lines:
  verdict iff exact ideal, full grade only ideal under any
  profile, penalty ≥ 0, monotonicity over arbitrary violation
  lists, closeness verdict-first, propagation fixpoint.
- `lean/UnboundedEngine.lean` — 41 theorems, 1,077 lines:
  generator ideal correctness ∀ w h, propagation uniqueness
  soundness + termination measure ∀ sizes, 1-cell difference
  ⇒ verdict 0 at any size, error-rate strictness.
- Prior corpus: `EvaluationSoundness` 19, `ConfigurableScoring`
  35, `Identification` 34, `NecessaryGate` 23, `SymbolLanguage`
  19, `CustomQuestions` 18, `ComplexityMechanisms` 28, and the
  rest of 26 files / 39,084 lines / 1,660 (theorem declarations, lemmas excluded) theorems total
  at issuance. The corpus has since grown into the linked
  `Foundation.lean` + `Master.lean` structure; current audited
  totals are in `lean/INDEX.md` and supersede this count.

Boundary: this proves the structural model, not the Rust binary.
Named premises (`Derived`, propagator soundness) and the f64-vs-Rat
float boundary are stated in `research/verification-matrix.md`.

## Code layer — bounded proof + property/fuzz (experimental proof)

- **Kani** (bounded model checking, supplementary):
Kani 0.68.0 / CBMC 6.11.0 (kani-verifier, offered by its authors
under either MIT or Apache-2.0; Mizan itself is Apache-2.0 only),
harnesses in `crates/engine-verify/src/kani_proofs.rs`
(repository-root-relative path)
(cfg(kani)-gated, not in normal builds). **4 scoring harnesses
verified, 0 checks failed, 17,133 checks total**:
`exact_ideal_characterisation` (unwind 6),
`score_violations_invariants` (unwind 6),
`score_monotone_in_cell_mismatches` (unwind 6),
`score_invariants_with_rule_and_form_entries` (unwind 8).
**3 parser no-panic harnesses written but NOT verified**
(`parse_answer_text_no_panic`, `profile_from_json_no_panic`,
`profile_from_json_weight_slot_no_panic`, unwind 12/16/16): CBMC
timeout boundary, documented in-file; parser robustness rests
on proptest/fuzz evidence, not Kani. Bounded = supplementary;
unbounded claims rest on Lean induction layer only.
- **Proptest** (dev-dependency only, offered under either MIT or
  Apache-2.0; runtime
  stays std-only): 9 properties, 2,048–4,096 cases each
  (32,768 configured generated cases/run): scoring invariants, monotonicity,
  exact-ideal characterisation, parser no-panic ×3, closeness
  dominance, profile JSON roundtrip. Two real robustness bugs
  found by properties and fixed (deep JSON nesting crash,
  degenerate-vocabulary parse panic), each with regression test.
- **Differential fuzz Rust vs Python oracle**
  (`fuzz_differential.py` at the repository root, deterministic seed): 160 tasks,
  4,160 scored cases, 1,031 random-profile cases, 1,280
  monotonicity checks — divergences=0, false_pass=0,
  invariant_breaks=0, monotonicity breaks=0.
- **Boundary attacks**: 28 adversarial replies + 900 random
  flips + 180 generated tasks — 0 false pass, 0 crash,
  0 monotonicity violation.
- **Equivalence batteries** (ruler unchanged Python→Rust):
  81 tasks ideal+mutant ALL MATCH, semantic 4/4, legacy 52/52,
  axes 102/102, custom 24 + 12 rejected.

## Engineering gates (manager-run, 2026-12-18, from the repository root)

```
cargo fmt --check                                  # exit 0
cargo clippy --workspace --all-targets -- -D warnings  # exit 0
cargo test --workspace                             # exit 0, 100 tests (final hardening clean-room run)
RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps  # exit 0
python3 equivalence.py                        # ALL MATCH
python3 fuzz_differential.py                  # PASS (counts above)
```

## Project drawing tools (OSS, documented in ARCHITECTURE.md)

cargo-modules, tokei, cargo-arc 0.6.2 (either MIT or Apache-2.0,
`docs/arc-diagram.svg`), cargo-atlas 0.19.1 (either MIT or Apache-2.0,
`docs/atlas-dependencies.svg`), 3D code map from cargo metadata.
cargo-depgraph rejected (GPL), replaced by metadata DOT.

## Known limits (not certified away)

- No unbounded proof of the Rust binary itself; correspondence
  is structural + equivalence + fuzz + bounded Kani.
- Premise hH (held-out performance = general intelligence) is
  explicit and unproven by design; Mizan measures general
  capabilities, a necessary gate, not GI itself.
- Uniqueness certification is sound, not complete: some tasks
  stall and are excluded from headline measurement.
- CLI answer-format auto-detection heuristic is a documented
  surface boundary.
- Licensing/publication (updated after issuance): the project is
  licensed under the Apache License, Version 2.0 only (see
  `LICENSE` at the repository root) and is published at
  <https://github.com/mohamed0007hmmsa-blip/mizan>. The CI workflow
  (`.github/workflows/ci.yml`) is live on GitHub with three jobs
  (Rust, equivalence, Lean; no dependency-audit job); the gates
  above were also run locally.
