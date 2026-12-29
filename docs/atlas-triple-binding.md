# Atlas triple binding

Author: Mohamed

Date: 2026-12-25

License: Apache-2.0

## Idea

Bind three things per code segment — the code, its Lean proof, and a short generated English explanation — so that any change to one breaks the binding and the engine refuses until all three agree again.

The hard condition is that no detail may be omitted; brevity is subordinate to completeness. The purpose is that an agent reads the guaranteed short explanations instead of the whole project, spending far fewer tokens, without guessing what the code does.

The isolated prototype registry records, per segment, a code hash, Lean file hashes, an assumptions hash, and a deterministic English explanation generated from extracted facts, with no free model claims. The assumptions record covers proof level, capability, and gap.

## What was built and measured

- Registered real product segments: 164/164, with zero missing sources.
- Extracted facts covered by the explanations: 11,562/11,562.
- The extracted facts include public functions with their inputs and outputs, types, errors, panic/unwrap locations, constant bounds, proof level, the full capability statement, the full gap statement, and the name of each linked Lean theorem.
- Deleting one detail from an explanation was rejected in 164/164 cases.
- A clean registry passed in 164/164 cases.
- Code-change mutations were rejected in 164/164 cases.
- Proof-change mutations were rejected in 92/92 cases for segments with Lean; 72 segments without a bound Lean file were declared openly.
- Explanation-change mutations were rejected in 164/164 cases.
- Assumptions-change mutations were rejected in 164/164 cases.
- Swapped-explanation mutations were rejected in 164/164 cases.
- Fact questions answered from the explanation alone: 820/820, covering level, crate, function count, presence of a declared gap, and Lean files.
- During measurement, the file `crates/engine-text/src/dsl.rs` changed under the running merge round, and the guard caught it and rejected the stale registry. This was a live incident, not a simulation.

## Token economy against code and Lean

Token counts here are a declared estimate, not a specific model's tokenizer.

- Full no-omission explanations: approximately 116,699 tokens.
- Code: 1,777,498 tokens in the same declared estimate.
- Lean: 680,834 tokens in the same declared estimate.
- Code plus Lean: 2,458,332 tokens.
- The full explanations were therefore about 4.7% of code plus Lean, a saving of about 21x, with no extracted detail omitted.
- A truncated short explanation of 16,081 tokens was rejected under the completeness condition and is not counted.

## Lean proof and declared refutation

`TripleBinding.lean` compiled with exit zero and zero `sorryAx`. In the declared scope, validity is equivalent to equality of the four bound records — code, proof, explanation, and assumptions — any change to code, proof, explanation, or assumptions is rejected, and deleting a detail breaks coverage.

Declared refutation: hash integrity alone does not prove that the explanation is true. Truth comes from deterministic generation from extracted facts plus the completeness gate, and hash collision resistance is an external assumption.

## Dynamic change loop

The dynamic form was measured on isolated copies of 36 real segments: when the project changes, the engine requires proof work for the new code, and once code and proof agree again the explanation is generated immediately as a layer above them.

- Initially valid: 36/36, with full coverage in 36/36 and facts covered 2,793/2,793.
- Semantic changes — a new function, a constant bound, an error type, and a deleted function, with 9 cases per type — were rejected in 36/36 cases.
- A proof obligation was issued in 36/36 semantic-change cases, listing exactly the changed facts, matching an independent recomputation in 36/36 cases.
- While an obligation remained open, verification attempts were rejected in 108/108 cases.
- While an obligation remained open, a card-only fix was rejected in 36/36 cases.
- While an obligation remained open, a proof-only fix was rejected in 36/36 cases.
- A complete fix — updated card plus updated proof — was accepted in 36/36 cases.
- After a complete fix, the explanation was regenerated in 36/36 cases, with full coverage of 2,847/2,847 facts and a valid triple in 36/36 cases.
- Explanation generation time per segment was a median of about 2.2 milliseconds and a maximum of about 35 milliseconds.
- A comment-only change broke the hash in 36/36 cases while the fact difference was empty; recorded rebinding succeeded in 36/36 cases only when every changed line was an ordinary comment or blank, and the explanation did not change.

Declared refutations for the dynamic loop: a change to a private function that is not extracted is not bound automatically and requires explicit acknowledgement; a comment line inside a multiline string can fool the line-based rule, so a product implementation must compare parser tokens rather than lines; and the updated proof in the prototype is a hash-and-card match only, not a semantic proof of the new behavior, with that gap declared and unproven.

## Information availability and tokens

There was no local model available for this measurement, so the result below is deterministic extraction declared as a proxy for information availability, not a measurement of an actual model's comprehension.

The measurement covered 164 segments and 17,067 questions.

- On extracted-fact questions, the explanation alone answered 13,565/13,642 correctly (99.436%), against 13,642/13,642 for code, proof, and card together.
- The 77 losses on extracted-fact questions came from extraction limits involving compound inputs and textual bounds.
- On questions about unextracted details — private functions, fields, imports, and theorem texts — the explanation answered only 164/2,441. This is the current extraction limit, declared openly.
- On negative questions, where the asked fact was absent, the explanation answered 984/984 without hallucination.
- In the declared token estimate, the explanation used 116,699 tokens against 3,347,866 tokens for the code, proof, and card arm.
- On the exactly equal-accuracy question subset of 11,611 questions, where both sides answered 11,611/11,611, the explanation consumed about 3.4% of the tokens, about 29x fewer at the same quality on that subset.
- No claim of equal overall quality is made, because total accuracy was not equal.

## Prior art position

This is presented as a novel composition, not as novel parts, and the position is time-sensitive. A deep search on 2026-12-25 found no exact triple system in the indexed English web, with a 2025-2026 focus: every component exists separately, mostly from 2026. The least prior art was found for completeness as a hard gate, and for deterministic rendering from a fact schema making omission mechanically detectable.

This is not a claim of world-first. Private or unindexed work may exist.

## Declared limits

- Completeness is guaranteed relative to automatically extracted facts. A semantic detail inside a function body that is not represented in its signature or card can escape extraction itself.
- The next step is deeper extraction of bodies, branches, fields, side effects, and theorem texts, with its misses measured by red attack, and measurement of an actual model's comprehension when a local model or interface is available.
- Segments without a bound Lean file: 72/164. For those, the triple is code, explanation, and assumptions without proof, declared openly rather than hidden.
- Token counts are a declared estimate, not a specific model's tokenizer.
- This was an isolated prototype measurement; product integration is after the running merge round, with review.

## Atlas binds itself (2026-12-27, integrated in the product; 36/36 since 2026-12-28 rung10)

The triple binding is now applied to Atlas itself in the shipped
tree, not in an isolated packet. Denominator declared (36 named
segments, denominator lock v2 rung10 expansion 2026-12-28): the 33
segments of crate `mizan-atlas-tools`, the two `reproduce_atlas`
segments in `mizan-small-tools` (items 34-35), and the gate segment
`crates/mizan-gates-a/src/bin/check_atlas_selfbind.rs` itself
(item 36 of 36), bound to the same standard. Declared residual:
`outside_denominator` lists the 11 other `mizan-gates-a` segments,
and every segment of every other crate is outside this denominator
by declaration (36 named segments only, of 234 proof-map entries).
Per segment, `proof-map/atlas-selfbind-registry.json`,
`proof-map/ATLAS-SELFBIND-EXPLANATION.md` and
`lean/AtlasSelfBind.lean` bind source and proof-card fingerprints,
correspondence level, proof-map Lean link, contract text,
extracted items (1311 fn of 1640 items under the declared syntactic
scope; 0 of 36 segments without extracted items) and the
deterministic explanation. The Rust gate `check_atlas_selfbind`
regenerates and verifies all three byte-for-byte and is wired in
CI traceability; the Lean file's 59 theorems all print no axioms.
Behavioral obligations (obligations lock v3, 2026-12-28): 230
registered executable obligations (at least 4 per segment, at least
8 in each segment with at least 50 extracted fn; distinct body-named
target fn 107 of 1311, naming-inflation guard), each with a named
planted fault, gate-enforced floors. An append-only local hash-chain anchor
(`proof-map/atlas-anchor.json`, outside the `--write` regeneration
path) detects a coordinated rewrite of the bound set while the
anchor file is intact.

Limits, inseparable from those counts: model-level binding plus
sampled behavioral obligations plus local anchor only — not code
correctness, not Rust = Lean execution equivalence, not
completeness over the 1311 extracted fn. Rewriting the anchor file
too is detected only once an anchor root is published outside the
repo, which is pending Mohamed's decision (no key generated in
his identity).
