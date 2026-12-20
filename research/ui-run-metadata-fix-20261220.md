# UI run-metadata fix — cross-run identity + range counts (2026-12-20, local, no upload)

Owned: `crates/engine-cli/src/ui.html` + `ui.rs` only. Display/metadata
only; no scoring, prompt, seed-draw, or task change. Clean complete run
numbers unchanged apart from the added identity line and counts beside
the strength/weakness ranges (per-family lines byte-identical, verified
in node).

## Reproduced before fixing (concrete)

- Page sends `preset`, `count`, and a fresh random
  `seed_start: Math.floor(Math.random()*1000000)+1` on every run, but
  `RunState` held only `running/done/total/results/error` and the
  status JSON had no `preset`/`requested_count`/`seed_start` key: the
  identity was discarded at start.
- Final report for a clean run (preset hard, count 12, seed_start
  424242; symmetry 3/4, relational-rules 2/4, tiling 1/4) rendered
  exactly: "نطاق القوة: symmetry، relational-rules / نطاق الضعف:
  tiling" plus per-family lines. It mentioned neither 424242, nor
  hard/صعبة, nor the requested 12 as run identity — a second run with
  a different seed/preset/count looked directly comparable.
- Strength/weakness lines carried no counts: symmetry 3/4 (75%) and
  relational-rules 2/4 (50%, exactly at the ≥50% threshold) read as
  identical evidence; tiling 1/4 (25%) showed no denominator.

## Fixes (ui.html + ui.rs)

- `RunState` gains `preset: Option<String>`,
  `requested_count: Option<usize>`, `seed_start: Option<u64>`, set
  synchronously in `POST /api/run` from the values already chosen
  there, before the worker thread spawns (so even a no-session or
  bad-preset failure keeps its identity). Status JSON emits them;
  before any run they are `null` (no data), never invented.
- Final report opens with an identity line: preset (Arabic label +
  raw value), requested count (as received, before the 1..=200
  clamp), total run tasks, completed, scored, and seed_start, plus
  the warning that a run with a different seed/preset/count is a
  different task set, not the same ruler. Missing identity fields
  render "لا بيانات".
- Strength/weakness headings name the threshold (50% فأكثر / أقل من
  50% صحيحة تمامًا) and each family carries its counts from
  `per_family`: `symmetry (3/4، 75.0%)`,
  `relational-rules (2/4، 50.0%)`, `tiling (1/4، 25.0%)`. A family
  absent from `per_family` or with total 0 renders "(لا بيانات)",
  never a fabricated fraction.
- Tests: 3 new in ui.rs — identity JSON + pre-run nulls, identity
  stored at run start (via `handle` POST /api/run), page identity/
  range-count strings.

## Verification

- Node, executing the actual page script with DOM/fetch stubs:
  clean hard/12/424242 report as above; easy/30/777 identity visibly
  different; null identity → "لا بيانات" ×3, no invented seed;
  requested 500 vs total 200 vs completed 150 vs scored 140 all
  printed (clamp/incompleteness visible) with the unequal-denominator
  warning kept; empty run ranges still "لا بيانات — لا مهام مقاسة"
  with identity printed. `node --check` on extracted script: OK.
- `rustfmt` on ui.rs. `cargo test -p engine-cli`: 55 lib + 5 bin
  passed, 0 failed (was 52 + 5; +3 new).

## Limits

- `seed_start` is the starting seed, not a contiguous range of
  accepted per-task seeds: battery slots start at `seed_start+slot`
  and relational tasks at `seed_start+1_000_003+slot`, and individual
  accepted seeds can shift by retry attempts (certificate/distinctness
  gate). Preset + requested count + seed_start together are the run
  identity that regenerates the same task set on the same engine
  build; the report does not claim a seed range.
- Identity does not by itself make two runs comparable: same
  identity on a changed engine build can still produce different
  tasks, and provider/model identity is still not printed in the
  report (connected model is shown in the connect section only).
- Requested count is printed as received; when it was clamped
  (outside 1..=200) the total-tasks figure beside it shows the
  effective size, but the report does not use the word "clamped".
- A seed_start above 2^53 sent via the API would lose integer
  precision in the browser's JSON parsing; the page itself draws
  seed_start in 1..=1_000_000, so UI-started runs are exact.
