# Code and proof organization — نظام التنظيم

Goal: a huge engine that a human programmer or a language model can navigate,
change, and re-verify fast, without reinventing the same proof or helper
hundreds of times.

## Canonical home (target state)

Debt at that snapshot, measured 2026-12-22 with namespace-aware statement
identity (see Ratchet gate): 62 exact-duplicate extra copies and
30 full re-proof groups over the then-current 73 Lean files / 3,340 theorems
(re-measured 2026-12-22 after integrating the three *Fortify.lean
files, which added zero duplicates: still 62 extra copies / 30 groups;
historical snapshot, not re-measured over the current 77-file corpus).
This exceeds the 57/27 baseline, so the organization gate currently
fails; the rise came with integrated theory files and must be deduped
or the baseline raised only by a reviewed change naming each duplicate. The
baseline was recalibrated the same day in a separate reviewed change
(`research/loop-round-20261221-next5.md`) from the pre-namespace-aware
106/66 down to exactly the measured 62/31, then lowered to 57/27 by
earned dedup (`research/loop-round-20261221-next6.md`: three generic
counting helpers moved to `Foundation.lean`, nine full re-proofs
deleted), with zero headroom throughout: the
old 44/35 slack was an artifact of the counting change (verbatim
definitions copied under different namespaces no longer collide),
not debt repaid, so keeping it would have let 44 new extra copies in
silently. Any rise now fails the gate and needs a reviewed baseline
change naming the new duplicate; dedup lowers the baseline.
Counted inside the earlier 57/27, named rather than absorbed, is the pair
`BayesSelect.refute_greedy_not_batch_optimal` /
`InferKernel.refute_pair_greedy_not_batch_optimal` (identical
arithmetic refutation, 1 extra copy and 1 full re-proof group):
both files are standalone, each carries its own mandatory
refutation, and coupling them by an import only to flatter the
count was rejected.
Twenty-six Rust files are at least 1,500 lines (largest 6,189),
against the new-file budget below.

## Rules (one thing, one home)

- Generic Lean lemmas live once in `lean/Foundation.lean` under
  `MizanFoundation`. Family files import it and keep only a short alias with
  their public name when that name is part of their stated claim.
- Family/model theorems live once in their family Lean file. A second file
  that needs the same statement imports the canonical file or Foundation; it
  does not copy the proof body. Refutations are not duplicates: a theorem and
  its counterexample/refutation are different claims and both stay.
- Rust helpers live in the lowest crate that owns the concept
  (`engine-core` for shared primitives). Higher crates import; they do not
  copy parsing/JSON/scoring helpers.
- Every Rust segment has one adjacent proof card (`proof-map/`); theorem
  bodies are never copied beside code.

## Ratchet gate

```sh
cargo run --locked -p mizan-gates-a --bin check_organization            # gate: duplication must not rise
cargo run --locked -p mizan-gates-a --bin check_organization -- --report   # audit: top duplicate groups
cargo run --locked -p mizan-gates-a --bin check_proof_map               # segment -> proof card gate
sh lean/count.sh                               # theorem/index count gate
```

The organization checker strips Lean comments, anonymizes theorem names, and
counts exact duplicate statements. Since 2026-12-21 statement identity is
namespace-aware: a reference to a definition declared earlier in the same
file is rewritten to its fully qualified name (enclosing namespace stack,
`open` namespaces, inductive constructors), so statements about
namespace-distinct definitions no longer collide, while copies about the
same qualified definition still do. Short aliases to a canonical proof are
reported separately from full re-proofs. Baselines in the checker may only
fall; raising one requires a reviewed explanation in the change description.
Exact-text equality is a floor, not semantic equivalence: a renamed copy of
a definition is not detected, and verbatim copies under different namespaces
now need human/model review before merging, because the checker no longer
counts them.

## Fast development in a huge tree

1. Start at the crate `lib.rs` header (responsibility, dependencies,
   must-not, trust boundary), then the segment proof card, then public types,
   then tests at the tail.
2. Change one seam at a time. Splits are move-only with re-exports preserving
   public paths; behavior changes are separate changes.
3. Run the smallest gate first (owning crate tests + proof-map + organization),
   then the direct Rust tests touched, then the full workspace/Lean gate.
4. New file budget: aim below 1,500 lines and one responsibility. A new large
   file, or growth of an existing large file, needs a split plan in the same
   change.
5. New proof budget: search Foundation and the family index first
   (`grep -R "theorem <name>" lean/` and the organization report). If the
   statement exists, import/alias it. If it is a generalization, prove the
   general form once in Foundation and derive the special cases.

## Split order (seam quality, not raw size)

Complexity mechanisms, custom parse/validate/generate/verify, axes, mosaic
mechanisms, drawing families, relational/battery/shortcut gate. Each split
creates new segments, so each needs new proof cards and manifest rows in the
same change; the proof-map gate enforces this.
