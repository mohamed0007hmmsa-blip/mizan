# UI token / cancel / escaping — verified open, fixed, refuted (2026-12-21)

Local only. No publish/push, no provider/model calls (demo mode and a
local never-answering listener only). Files touched: `crates/engine-cli/src/ui.rs`,
`crates/engine-cli/src/ui.html`, this note, `research/loop-log.md`.
**Packet warning:** these edits stale `research/publish-evidence-20261221.json`
(fresh at ~07:09 Cairo before this round); the next publish must refresh it.

## Verified open before fixing (attack first, live probe on the old binary)

All three recorded items were genuinely open; none was already fixed.

1. **No UI token at all.** `GET /api/status`, `POST /api/connect` (demo) and
   run start all answered 200 with no credential. Anyone who could reach the
   port — another local process/user, or any LAN neighbour under an explicit
   `--host` bind — could connect a key, start runs and spend it, disconnect,
   and read status/transcript. Worse, the origin gate treated *any* IP-literal
   Origin as local: `Origin: http://93.184.216.34` (attacker site on a bare
   public IP) POSTed successfully (200).
2. **No cancel.** `POST /api/run/cancel` was 404; no button existed. A run of
   up to 200 tasks, each provider call up to curl's 120s `max-time`, could only
   be stopped by killing the process. Disconnect did not help: the worker holds
   a session clone, so it kept spending the dropped key.
3. **HTML escaping holes.** No escaper existed in the page. Server/user/model
   strings were concatenated raw into `innerHTML`: error text (which reflects
   user input, e.g. an unknown preset `<img src=x onerror=alert(1)>` was
   reflected verbatim in run-status JSON and rendered raw), preset, family
   names, manual/trace model names, band/item ids, error patterns, attack
   intent/family/axis, space mode/certificate, `stop_reason`, JSON parse
   `e.message`. Prompt/reply and model ids were already safe (`textContent` /
   property assignment) — that part did not reproduce as a hole and was left
   as-is.

## Fixes (smallest correct change, ui.rs + ui.html only)

- **Token:** each process start mints a fresh 128-bit hex token
  (`/dev/urandom` on Unix; OS-seeded `RandomState` mixing fallback). The
  printed/opened URL carries it once (`/?t=...`); the page stores it in
  `sessionStorage`, strips it from the address bar, and sends
  `X-Mizan-Token` on every API call. The server serves nothing
  unauthenticated: page needs the query token, API needs the header,
  comparison is constant-time, and there is deliberately no open
  health/status route (status/transcript leak model + run). The token never
  appears in status/report JSON or the static page.
- **Origin gate tightened** (defence in depth): an Origin must now be this
  server's own authority (same host:port as `Host`, so explicit LAN `--host`
  use still works) or loopback. Public-IP and other-LAN-host origins and
  opaque `null` origins are rejected. Existing host/rebinding gate, 1MB body
  cap and provider-URL validation are unchanged and re-tested (live oversize
  body still 413; evil-IP origin now 403 even with a valid token).
- **Cancel:** `POST /api/run/cancel` + Arabic stop button. Runs carry a
  monotonic `run_id` (in status JSON and the start response); cancel naming a
  wrong id is 409 and changes nothing, cancel with no run/finished run is an
  idempotent 200 no-op, and the flag is reset at every run start so it never
  poisons the next run. The worker checks before every task and kills an
  in-flight curl child (stdout/stderr drained on threads, so no pipe
  deadlock); a killed in-flight task is no-data, never a provider-error row.
  Disconnect during a run also cancels. Cancelled runs keep completed rows,
  are labelled `cancelled:true` in JSON and in the page report/live line, and
  unrun tasks are no-data, not failures. Session/key survive a cancel, so the
  operator can rerun immediately.
- **Escaping:** one `esc()` in the page replaces exactly `& < > " '` and is
  applied to every string interpolated into `innerHTML` (errors, preset,
  family/range names, model/band/item/pattern/intent/axis/certificate/mode/
  stop_reason/first_error, parse messages, list joins via `map(esc)`).
  Server JSON already escaped correctly (`json_str`) and is now pinned by a
  round-trip test.

## Refutations (must still work — all tested)

- Correct token: page 200, demo connect, run completes 4/4 live; wrong/absent
  token 403 on page and API, and the correct token still works after wrong
  attempts. Query token does not authorize API; header does not authorize page.
- Arabic text and grid symbols (`ي +.#=`) round-trip byte-exact through JSON
  and are untouched by `esc()` (only the five HTML characters change).
- Cancel of a finished run: 200 `cancelled:false`, next run unaffected.
  Wrong-id cancel: 409, running run untouched. Cancel before worker start:
  0 results, `done+cancelled`, total > 0 (no-data, not failures).
- In-flight kill: a never-answering local endpoint is cancelled promptly
  (test bound 10s; curl alone would block 120s).
- Legitimate local/LAN page origins still pass the origin gate; named-host
  rebinding still blocked; provider-URL gate and body cap unchanged.
- Valid-run JSON fingerprint changed only by the two explicitly added fields
  (`run_id`, `cancelled`): length 902 → 931, hash updated in the test.

## Gates (actual output)

- `cargo test -p engine-cli --lib ui::`: 28 passed / 0 failed (was 22; +6 new:
  token gate, cancel semantics, cancelled-run-no-calls + disconnect-cancels,
  in-flight kill, page escaping pins, JSON Arabic/markup round-trip).
  First run: 26 passed / 2 failed (fingerprint length/hash, escaper assert
  typo + an over-broad raw-pattern assert that also matched safe
  `textContent` uses) — fixed and re-run green; disclosed, not hidden.
- `cargo fmt --check` (workspace): exit 0.
- `cargo clippy -p engine-cli --all-targets`: exit 0, no warnings shown.
- `cargo test --workspace`: exit 0, 671 passed / 0 failed / 1 ignored
  (665 before this round + 6 new UI tests).
- `python3 tools/check_organization.py`: exit 0 (ratchet OK).
- No Lean touched; no Lean claim.

## Remaining limits (honest threat model)

- The token is a bearer secret in the printed URL: anyone who can read the
  terminal output, browser history before the strip, or process memory can
  drive the UI. It stops other local processes/users, LAN neighbours and
  websites; same-user malware is out of scope for a local UI.
- `--host` LAN exposure is still warned about, not made safe for hostile
  networks: traffic is plain HTTP, so a LAN sniffer can capture the token.
  Loopback remains the intended mode.
- Cancel bounds waste to zero further calls plus killing the in-flight curl;
  a provider may still bill a request it already received.
- Escaping pins are source-shape tests (existing page-test style), not a
  browser-executed XSS proof; numeric fields from the server are still
  interpolated as numbers (finite-guarded where they are scores).
- `research/publish-evidence-20261221.json` is now stale; next publish must
  refresh the packet (and reseal as required) before any upload.
