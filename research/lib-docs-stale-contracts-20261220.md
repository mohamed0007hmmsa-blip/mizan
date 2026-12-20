# lib.rs doc-claims audit vs current code (2026-12-20)

Scope: doc comments in `rust/crates/*/src/lib.rs` only (10 files).
No logic/API changes. No upload. No model/provider calls.
Every claim below was checked against the implementing code
(file/function named), not against other docs.

Counting unit: one discrete claim (a count, a dependency list, a
contract sentence, a module-list completeness claim). 77 claims
checked: 54 true as written, 18 stale and fixed, 5 unverifiable
in this audit (listed at the end). Plus 8 omission notes added
where a current contract (empty-evidence / trust boundary) was
absent from the crate header entirely.

## Stale claims fixed (18)

### engine-verify (4)
1. "Hand-built inconsistent `Violations` can also read as
   exact-ideal with a positive penalty" — stale, opposite of
   current code. `Violations::validate` (scoring.rs) runs inside
   both `exact_ideal()` and `score_violations()`; contradictory
   counts are rejected loudly and never exact/full-grade.
   Fixed text also states the remaining limit: a consistently
   forged all-zero `Violations`/verdict argument is still
   caller-mintable (public fields).
2. "a verdict is defined by rule satisfaction, not by string
   equality with the ideal" — incomplete. `verify_drawing`
   (verify.rs): verdict 1.0 iff all rules satisfied AND NOT
   (task.unique AND drawing != ideal). It also trusts the
   forgeable `unique` flag; admission must re-prove first.
3. proptest sentence was split/garbled by the trust-boundary
   paragraph ("Runtime std only; proptest" ... "(MIT OR
   Apache-2.0) is a dev-dependency..."). Reassembled; verified
   against Cargo.toml (dev-dependency only, tests/proptest_scoring.rs).
4. Kani status absent. Now stated: 8 harnesses in
   `kani_proofs.rs`, bounded, edited 2026-12-20 (cover checks,
   rejection harness, contract-sync fixes) and NOT re-run since;
   Kani is not installed in this environment
   (`~/.cargo/bin` has no cargo-kani); parser harnesses never
   verified to completion. Do not cite as proven.

### engine-cli (4)
5. "re-exports 41 of the 50 public modules" — stale by one.
   Recount from `pub mod` lines: other crates have 49 public
   modules (audit 2, complexity 17, core 4, extensions 11,
   generation 1, rules 1, text 8, uniqueness 3, verify 2);
   facade re-exports 40; the 9 not re-exported list was correct.
6. "Must not contain engine logic" — false as written: the
   crate owns `analysis`, `battery`, `leaderboard`, `ui` plus
   the binary. Reworded to facade-vs-own-modules.
7. Paths: Python engine is `../engine/` relative to the
   workspace root (not `../../engine/`); Lean is `lean/` under
   the workspace root (not `../lean/`). Headline-unique sentence
   now names the battery re-proof gate and the legacy
   non-unique return path.
8. Panic/`try_*` convention overbroad: only 19 `pub fn try_*`
   exist workspace-wide. Now "where a `try_*` variant exists".

### engine-uniqueness (4)
9. "`prove_unique`, scales to any size" — overclaim: no size
   cap in code, but it can fail to prove. Reworded.
10. "`*_expanded` ... via one fresh representative" —
    incomplete: `expanded_alphabet` = palette + every
    rule-mentioned symbol + one fresh representative.
11. "Headline tasks are issued only with a proof from here" —
    not universal: extension families carry own certificates
    verified in engine-extensions. Scoped to core drawing tasks
    + `verify_task_certificate` re-proof.
12. Module list omitted `independent` (second semantics
    implementation / brute-force audit; never a headline
    confirmation). Added.

### Module-list incompleteness (4 more)
13. engine-audit: `stereotypy` module undocumented in header.
14. engine-complexity: `adaptive`, `adversarial`, `diagnostic`,
    `thinking_trace` missing (17 public modules total).
15. engine-extensions: `distort`, `nested`, `relational`
    missing (11 total); Lean path clarified to workspace root.
16. engine-text: `prompt_ast` missing (8 total), and
    "canonical/optimal descriptions" overclaimed — canonical is
    shortest-constructed, NOT a proven absolute minimum
    (description.rs header). Fixed both.

### engine-generation (1)
17. "must never issue a headline task without a uniqueness
    proof" hid the legacy path: `generate_task` can return
    `unique == false` (loop skipped / not attemptable; method
    `not-checked`/`unproven`). Propagation path never issues
    non-unique. Headline admission must refuse legacy non-unique
    via downstream re-proof. Now stated.

(Item 15 covers two stale claims -- module list and Lean
path -- so the 17 numbered items are the 18 stale claims.
The engine-cli unwrap sentence was also softened from
guarantee to convention; its underlying invariant is counted
under unverifiable below, not here.)

## Omission notes added (8)

Empty-evidence contracts, verified in code:
- engine-complexity: `diversity` empty reports are
  `no_data` + NaN statistics (Distribution, DiversityReport,
  leakage), `*_opt` Option accessors exist; raw fields stay
  `f64`, NaN weaker than Option, `no_data` flag forgeable.
- engine-extensions: `relational::break_report(&[])` is
  `no_data` with NaN score/interval, never "not broken";
  direct extension callers bypass registry validation.
- engine-cli: analysis/leaderboard/ui/binary render empty or
  non-finite aggregates as `no_data`/`null`, never bare
  NaN/Infinity tokens; rendering contract, not a type guarantee.
- engine-audit: WEAKER contract found — empty stereotypy
  battery is zeroed numbers + explicit flag, NOT no_data/NaN.
  A numbers-only consumer can mistake it for measured zero.
  Documented as-is; fixing the code was out of scope (docs only).

Trust-boundary notes added where absent: engine-audit,
engine-rules (`RuleResult` forgeable), engine-text (reports/
correspondence forgeable), engine-generation (returned Task
public fields). Already present and verified true in
engine-core, engine-cli, engine-complexity, engine-extensions,
engine-uniqueness, engine-verify: public fields are forgeable
by literal; gates hold only when code re-verifies.

## Verified true (54, summary)

- All 10 dependency lists match the crates' Cargo.toml exactly;
  engine-core has no dependencies and every other crate depends
  on it; only engine-cli depends on engine-complexity; nothing
  depends on engine-cli.
- Std-only runtime everywhere; proptest is the sole *direct*
  external dependency (dev-dependency, engine-verify; its
  transitive test-only packages are not direct dependencies).
- Nine audit baselines (`BASELINE_NAMES: [&str; 9]`); gain is a
  lower bound over that named class.
- Dataset >1000 entries (asserted in dataset.rs test); mosaic
  eight mechanism families; crosslingual shared `pair_id`;
  registry rejects extensions failing uniqueness obligation /
  certificate checks (extension.rs).
- `verify_task_certificate` exists and re-proves from the
  task's own rules/ideal, treating flag+method as claims.
- Scoring profiles cannot move the fixed verdict; content/form
  reported separately; manual_tests carry `headline:false`.
- Core helpers: exactly five root re-exports; `helpers` private.
- CLI examples print seed/task_id and are marked internal.

## Unverifiable in this audit (5)

1. "Remaining unwrap/expect sites are proven invariants only"
   (engine-cli): 1263 sites incl. tests; not audited site by
   site. Doc softened to convention.
2. Witness internal claims in engine-complexity header
   (syndrome exact decoding up to floor(r/2), one-check-fewer
   merged decoding, pcas disjointness): not re-derived here;
   left as written.
3. engine-extensions `general` as future image/3D/Blender
   kernel: design intent, no such adapters exist yet.
4. engine-generation "same seed = same task as Python, RNG
   call order exact": equivalence harness not run in this audit.
5. engine-text "prove its tasks unique before issuing" for
   every family: families set `unique = true` by construction
   paths not each re-verified here.

## Tests

`cargo test --workspace`: exit 0, 608 passed / 0 failed /
0 ignored across 26 test-result suites (including 10
doc-test suites, 0 doctests). Incident: the first run hit a
concurrent worker's mid-edit tree (engine-cli doctest could
not find `engine_extensions`; `complexity.rs:401` briefly
held an overflowing literal) after 590 passes in 17 suites;
that file is outside this task's ownership and was not
touched here. The clean re-run above is the result.

## Limits

Docs-only change: no code, API, seed, or scoring behaviour
changed. Public-field forgeability, NaN-weaker-than-Option,
zeroed empty stereotypy report, and unproven Kani harnesses
remain real limits of the code, now stated in the headers.
Nothing uploaded.
