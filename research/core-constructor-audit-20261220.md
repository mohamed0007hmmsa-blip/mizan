# Adversarial audit: engine-core constructors/helpers (2026-12-20)

Scope (owned files only): `engine-core/src/blocks.rs`, `helpers.rs`,
`program.rs`, `pyrng.rs`, `pyset.rs` (`lib.rs` unchanged).
No upload, no model/provider calls. Tightening only; no public
signature changed (one addition: `Drawing::try_empty` +
`MAX_DRAWING_CELLS`).

Residual addressed: "Constructors in engine-core still panic on
empty ideal/unknown shape; hand-mutated tasks bypassing them are
rejected cleanly by the gates" (audit-uniqueness-generation audit).

## Fingerprint (valid-input behaviour byte-identical)

Scratch harness (outside the repo) hashing valid behaviour of all
five files: drawing rows/json/symmetry/counts, task/rule JSON,
PyRandom random/randrange/randint/stepped-randrange/sample/shuffle/
getrandbits over seeds 0/1/42/1207/u64::MAX, PySet order/copy/
difference, py_int_hash values, py_repr/json/splitlines vectors.
FNV-1a pre `667964bdaca905de`, post `667964bdaca905de` (identical).

## Reproduced first, exact counts (45 adversarial cases)

Pre-fix: 25 panics, 15 corrupt-accepted/vacuous, 5 clean.
Post-fix: 15 panics, 6 accepted (all documented below), 24 clean.

### Panics fixed (10)

- `neighbours4(i64::MAX, i64::MIN)`: overflow panic (debug) / wrap
  (release) -> saturating neighbours.
- `Drawing::try_from_cells(usize::MAX/2, 1, [])`: a *checked*
  constructor panicked on capacity overflow before validating ->
  dimensions validated before allocation; zero dims and grids
  above `MAX_DRAWING_CELLS` (16,777,216, the bound the
  uniqueness/generation gates already use) are clean `Err`.
  New `Drawing::try_empty` does the same; `Drawing::empty` on
  huge dims now panics with that message instead of OOM/abort.
- `Drawing::is_symmetric("diagonal")`: panic -> `false`
  (fail-closed; corrupt rule axes reach this via the checkers).
- `py_int_hash(i64::MIN)` and tuple hash `(MIN, MIN)`: `-n`
  overflow -> i128; matches CPython (`hash(-2**63) == -4`,
  tuple `9047816064206238837`).
- `randint(0, i64::MAX)`, `randint(i64::MIN, i64::MAX)`,
  `randrange_range(MIN, MAX, 1)`, `(0, MAX, MAX)`,
  `(MAX, MIN, -1)`: `b + 1` / `stop - start` / `width + step`
  overflow -> i128 arithmetic with CPython-exact draws
  (`_randbelow(2^64)` draws `getrandbits(65)` with rejection);
  seed-1 vectors pinned in tests against CPython output.
- `sample_indices(usize::MAX, usize::MAX)`: `k * 3` overflow ->
  saturating setsize + `try_reserve` guards; still a panic
  (returning usize::MAX elements is inherent) but a clean
  message, never overflow/OOM-abort. PySet table sizing got the
  same checked/saturating treatment (unreachable without an
  already-huge table, but no wrap into a corrupt small table).

### Corrupt-accepted / vacuous passes fixed (9)

- `is_symmetric` returned `true` for a block sitting in cell
  (0,0) but claiming position (1,0) (its claimed mirror was its
  own cell), and for a ragged drawing with an extra empty row ->
  shape mismatch or block not at its own `(x, y)` is `false`.
- `Task::try_new` accepted: empty `task_id`, empty alphabets,
  duplicated alphabets, ragged ideal `cells`, ideal block at a
  wrong position, corrupt ideal tokens -> all clean `Err`
  (candidate drawings stay permissive for scoring; the reference
  ideal does not).
- `Task::to_json` emitted invalid JSON (`NaN`) for a hand-mutated
  non-finite `position_rule_fraction` -> `null`; finite values
  byte-identical.

### Accepted on purpose (6, documented in code)

- All-empty valid drawing `is_symmetric` = true (mathematical
  truth; uniqueness gates reject empty ideals separately).
- Empty `rules` in `Task::try_new` (compositional tasks carry
  none; difficulty floor is a separate gate).
- Ideal blocks outside the alphabets, and unknown/malformed/
  duplicated rules, still pass `Task::try_new`. Tightening these
  was implemented, then reverted: it broke designed downstream
  paths (engine-audit relabels a corrupt-rule task without
  panicking; stereotypy measures search space from alphabets
  whose ideal is outside them). The certificate gate
  (`verify_task_certificate`) remains the validator that rejects
  them cleanly. The container stays a container for these two
  classes; this is now stated in the constructor doc.

### Panics that remain (15, signature-forced, documented)

Python-raise wrappers with no error channel and no honest safe
value: `Block::new`/`Drawing::new`/`Rule::new`/`Task::new`
(invalid input, incl. empty ideal), `Drawing::empty` (zero/huge),
`Drawing::at` (outside grid), `rule_param_order` (unknown kind;
returning `&[]` could vacuously pass a renderer), `Rule::get`
(absent param; `get_opt` exists), `randrange` empty range / zero
step, `choice` from empty, `getrandbits(k > 128)` (return type
cannot hold it), `sample` k > n, `sample` of usize::MAX.
Every one now panics with a precise message; none is an overflow,
wrap, or allocator abort. Checked alternatives exist for the
constructors (`try_new`/`try_from_cells`/`try_empty`).

## Helpers limit (not fixed)

`py_repr_str` escapes C0 controls and DEL but emits other
non-printable Unicode literally, where CPython escapes them
(`'\xa0'`, `'\u2028'`, `'\u200b'`; 712 ranges in CPython 3.12).
Std has no printable table; embedding one is disproportionate and
version-sensitive. Evidence strings carrying such characters
diverge from Python; scoring compares tokens, not reprs, so no
verdict is affected. Documented on the function.
`py_splitlines`/`json_escape` verified against CPython vectors
(new tests; helpers had none). PySet add/discard churn 20,000 ops
vs a std reference: 0 mismatches.

## Tests

7 new tests (blocks 1, program 1, pyrng 1, pyset 2, helpers 2).
`cargo test -p engine-core`: 18 passed, 0 failed.
Clippy `--all-targets` on engine-core: 0 warnings. rustfmt
applied to the 5 edited files.
`cargo check --workspace --all-targets`: clean.
`cargo test --workspace --no-fail-fast` (extra, beyond the
required checks): all crates green except engine-complexity
`diversity_adversarial`, which failed on the privilege gate
while `diversity.rs` was being edited concurrently by another
worker (file mtime changed during the run; held_out test went
from failing to passing between runs). Not edited here; core
changes do not alter generated-task output (fingerprint above).
