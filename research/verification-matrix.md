# Mizan (ميزان) — Verification Matrix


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

Date: 2026-12-18. Scope: Rust engine workspace at the repository
root (the Cargo workspace root — there is no `rust/` subdirectory
in the published layout; crates live under `crates/`) + Lean proof
corpus (`lean/`, also at the root). The workspace now has **10
crates** (the original nine plus `engine-extensions`, added before
the v0.1.0 release). Historical note: the evidence counts in this
matrix were recorded when the workspace had 9 crates
(~35.2k lines incl. tests/examples, measured on that scope);
they are kept as recorded rather than silently re-scoped, and the
tenth crate's own evidence is tracked in its crate documentation
and `ARCHITECTURE.md` until this matrix is re-issued.

**How to read this matrix.** Three evidence layers, never conflated:

1. **Unbounded-proven (model, all sizes)** — Lean theorems quantified
   over every finite grid size / list length / count, proved by
   induction, no size bound. This proves the *mathematical model*
   that mirrors the Rust algorithm structure step-for-step. It is
   **not** a proof of the Rust binary.
2. **Bounded-proven (code)** — Kani/CBMC model checking of the actual
   Rust code within explicit bounds (unwind limits, input sizes).
   Supplementary to layer 1, clearly labeled bounded.
3. **Tested** — property/fuzz/equivalence batteries with exact case
   counts. Experimental evidence, not proof.

"Unbounded" means: for every finite size B there are tasks larger
than B and the theorems hold at each. An actually infinite grid is
not a task and is not claimed (`UnboundedEngine.lean`:
`tasks_unbounded`, `every_task_finite`, `no_uniform_size_bound`).

## Matrix

| Criterion | Unbounded Lean (model) | Bounded Kani (code) | Tested (counts) | Unproven / boundary |
|---|---|---|---|---|
| Verdict = 1 iff exact proven ideal; any 1-cell difference ⇒ 0, all sizes | `RustCorrespondence.lean` `verdictOf_eq_one_iff`, `verdictOf_eq_zero_of_not_exact`; `UnboundedEngine.lean` `verdict_eq_one_iff`, `verdict_zero_of_one_cell_diff_all_sizes`; `EvaluationSoundness.lean` (19 thm) | see Kani section below | fuzz differential: 160 tasks, 4,160 cases, false_pass=0; boundary attacks 28 replies + 900 flips, 0 false pass | Rust binary itself not proven; correspondence structural + tested |
| Full grade 1.0 only exact ideal under ANY scoring profile; verdict passthrough | `ConfigurableScoring.lean` (35 thm); `RustCorrespondence.lean` `scoreViolations_passes_verdict_through`, cap theorems | see Kani section | proptest invariants 4,096 cases; fuzz profile cases 1,031, invariant_breaks=0 | f64 rounding vs Rat model (see float boundary) |
| Penalty ≥ 0, relative score ∈ [0,1], monotonicity (more violations never help) | `RustCorrespondence.lean` `penalty_nonneg`, `penalty_mono_*`, `relativeScore_antitone_of_penalty_le` — induction over violation lists, all lengths | see Kani section | proptest monotonicity 4,096 cases; fuzz monotonicity checks 1,280, breaks=0 | strict monotonicity collapses at zero weights / zero total (refuted forms, witnesses in Lean) |
| Closeness ordering: verdict-first dominance | `RustCorrespondence.lean` closeness theorems; `Dominance.lean` | — | proptest closeness dominance 2,048 cases | profile choice can flip relative ranking of two imperfect replies (legitimate dispute space, witness proven) |
| Generator ideal correctness, all sizes | `UnboundedEngine.lean` `generator_ideal_correct_all_sizes` (∀ w h) | — | equivalence battery 81 tasks ideal+mutant ALL MATCH; legacy 52/52; axes 102/102 | `Derived` premise: Rust `derive_*` honouring it is tested, not proven |
| Propagation uniqueness soundness + termination, all sizes | `UnboundedEngine.lean` `certified_unique_all_sizes`, `certified_exactly_one_all_sizes`, `runLoop_stable_of_fuel`, measure induction; `Propagation.lean` | — | generated-task ideal pass 180/180 in boundary sweep | soundness ≠ completeness: certification may stall (`certification_may_fail` witness); unproven tasks excluded from headline |
| Parser robustness (no panic on arbitrary input) | — (code property) | see Kani section (bounded bytes) | proptest arbitrary-text no-panic 4,096 cases ×3 parsers; adversarial fuzz replies incl. unicode/emoji/5,000-char/injection, 0 crashes | unbounded-length inputs tested, not proven; two real bugs found+fixed by proptest (deep nesting, degenerate vocabulary) |
| Python ↔ Rust ruler equivalence | — | — | equivalence.py 81/81 + semantic 4/4 ALL MATCH; equivalence_new 24 custom + 12 rejected; equivalence_axes 102/102; equivalence_legacy 52/52; fuzz differential 4,160 cases divergences=0 | tested, not proven; CLI format auto-detect heuristic (word iff `=` or `,` present) is a documented surface boundary vs Python default |
| Symbol-language expressiveness / custom-question conversion | `SymbolLanguage.lean` (19 thm), `CustomQuestions.lean` (18 thm), `Infinitude.lean`, `AxesCardinality.lean` | — | custom/compositional/axes Python tests 159 | ambiguous glyph encoding refuted; public conditions alone do not pin glyph (witness) |
| Identification / necessary gate (measurement theory) | `Identification.lean` (34 thm), `NecessaryGate.lean` (23 thm), `ComplexityMechanisms.lean` (28 thm) | — | transfer experiments (history) | premise hH explicit, unproven by design; no finite in-engine package eliminates it (proven boundary) |

## Kani bounded proofs (code layer)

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

## Lean evidence (this round, manager-compiled)

```
lean lean/RustCorrespondence.lean   # exit 0, 108 theorems, 2,095 lines, 0 sorryAx
lean lean/UnboundedEngine.lean      # exit 0, 41 theorems, 1,077 lines, 0 sorryAx
```
Toolchain Lean 4.36.0 (pin: `leanprover/lean4:v4.36.0`,
carried by the `lean-toolchain` files), standalone, no Mathlib,
no `native_decide`. One-command check of the whole linked corpus
from the repository root: `sh lean/build.sh`.
Full corpus at the time of this round: 26 files, ~38.9k lines, 1,660 (theorem declarations, lemmas excluded) theorems (counted
2026-12-18 after this round). The corpus has since grown into the
linked `Foundation.lean` + `Master.lean` structure; current totals
are audited in `lean/INDEX.md`, which supersedes the count above.

## Exact boundary (what is NOT claimed)

- No unbounded proof of the Rust binary as code (the 35.2k-line
  figure above is the historical 9-crate scope of this round; the
  current 10-crate workspace is larger).
  Unbounded = induction over all finite sizes on the structural
  Lean model; code correspondence is inspection + equivalence +
  fuzz + bounded Kani.
- Floats: Lean model uses Rat; Rust uses f64. Summation order and
  rounding can differ in last bits; invariants (sign, cap,
  monotonicity) are what is proven/tested, not bit-equality.
- Empirical claims (model scores, transfer, hH) remain empirical.
