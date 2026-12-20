# Code and proof organization — نظام التنظيم

Goal: a huge engine that a human programmer or a language model can navigate,
change, and re-verify fast, without reinventing the same proof or helper
hundreds of times.

## Canonical home (target state)

Current debt, measured 2026-12-20: 106 exact-duplicate extra
copies and 66 full re-proof groups remain; the organization
ratchet allows those numbers only to fall. Twenty-three Rust
files are at least 1,500 lines (largest 6,189), against the
new-file budget below.
s (one thing, one home)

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
python3 tools/check_organization.py            # gate: duplication must not rise
python3 tools/check_organization.py --report   # audit: top duplicate groups
python3 tools/check_proof_map.py               # segment -> proof card gate
sh lean/count.sh                               # theorem/index count gate
```

The organization checker strips Lean comments, anonymizes theorem names, and
counts exact duplicate statements. Short aliases to a canonical proof are
reported separately from full re-proofs. Baselines in the checker may only
fall; raising one requires a reviewed explanation in the change description.
Exact-text equality is a floor, not semantic equivalence: same statement under
different local definitions still needs human/model review before merging.

## Fast development in a huge tree

1. Start at the crate `lib.rs` header (responsibility, dependencies,
   must-not, trust boundary), then the segment proof card, then public types,
   then tests at the tail.
2. Change one seam at a time. Splits are move-only with re-exports preserving
   public paths; behavior changes are separate changes.
3. Run the smallest gate first (owning crate tests + proof-map + organization),
   then equivalence batteries touched, then the full workspace/Lean gate.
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
